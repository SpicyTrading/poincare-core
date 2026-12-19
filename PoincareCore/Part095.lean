/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Data.Finset.Max
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import PoincareCore.Part092
import PoincareCore.Part093
local notation:max "Qa" => TangentSpace
local notation:max "Qb" => EuclideanSpace
local notation:max "Qc" => TopologicalSpace
local notation:max "Qd" => ContMDiffOn
local notation:max "Qe" => ChartedSpace
local notation:max "Qf" => IsManifold
local notation:max "Qg" => ContinuousOn
local notation:max "Qh" => ContDiffOn
local notation:max "Qi" => NormedAddCommGroup
local notation:max "Qj" => HasDerivAt
local notation:max "Qk" => MDifferentiableAt
local notation:max "Ql" => DifferentiableAt
local notation:max "Qm" => MeasurableSpace
local notation:max "Qn" => ContMDiffAt
local notation:max "Qo" => NormedSpace
local notation:max "Qp" => IsCompact
local notation:max "Qq" => BorelSpace
local notation:max "Qr" => HasDerivWithinAt
local notation:max "Qs" => HasCompactSupport
local notation:max "Qt" => Continuous
local notation:max "Qu" => IsContinuousRiemannianBundle
local notation:max "Qv" => ConnectedSpace
local notation:max "Qw" => TendstoUniformlyOn
local notation:max "Qx" => ContDiff
local notation:max "Qy" => ContinuousMap
local notation:max "Qz" => LipschitzOnWith
local notation:max "Ja" => OpenPartialHomeomorph
local notation:max "Jb" => ContMDiff
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
noncomputable section
open CategoryTheory Limits TopologicalSpace Set
universe u
namespace Poincare.Topology
variable {I W : Type u} [Qc I] [Qc W]
def b4d
    (f : C(I, W)) (hf : _root_.Topology.IsOpenEmbedding f)
    (R : Compacts W) (hR : (R : Set W) ⊆ Set.range f) : Compacts I :=
  ⟨f ⁻¹' (R : Set W), hf.isEmbedding.isCompact_preimage' R.isCompact hR⟩
theorem e8b
    (f : C(I, W)) (hf : _root_.Topology.IsOpenEmbedding f)
    (R : Compacts W) (hR : (R : Set W) ⊆ Set.range f) :
    f '' (b4d f hf R hR : Set I) = (R : Set W) := by
  exact image_preimage_eq_of_subset hR
theorem aeSn
    (f : C(I, W)) (hf : _root_.Topology.IsOpenEmbedding f)
    {R R' : Compacts W} (jc2 : R ≤ R')
    (hR : (R : Set W) ⊆ Set.range f)
    (hR' : (R' : Set W) ⊆ Set.range f) :
    b4d f hf R hR ≤
      b4d f hf R' hR' := by
  intro x hx
  exact jc2 hx
def cNQ [T2Space W]
    (f : C(I, W)) (hf : _root_.Topology.IsOpenEmbedding f)
    (R : Compacts W) (hR : (R : Set W) ⊆ Set.range f) (q : Nat) :
    aRE (R : Set W) q ⟶
      a6e I q :=
  let S := b4d f hf R hR
  arR
      (show (R : Set W) ⊆ f '' (S : Set I) from
        (e8b f hf R hR).symm.le) q ≫
    (a45 f hf S q).hom ≫
      aJr S q
theorem nJF [T2Space W]
    (f : C(I, W)) (hf : _root_.Topology.IsOpenEmbedding f)
    {R R' : Compacts W} (jc2 : R ≤ R')
    (hR : (R : Set W) ⊆ Set.range f)
    (hR' : (R' : Set W) ⊆ Set.range f) (q : Nat) :
    arR jc2 q ≫
        cNQ f hf R' hR' q =
      cNQ f hf R hR q := by
  let S := b4d f hf R hR
  let S' := b4d f hf R' hR'
  have e9N : S ≤ S' :=
    aeSn f hf jc2 hR hR'
  have slb : (S : Set I) ⊆ (S' : Set I) := e9N
  have hRi : (R : Set W) ⊆ f '' (S : Set I) :=
    (e8b f hf R hR).symm.le
  have sld : (R' : Set W) ⊆ f '' (S' : Set I) :=
    (e8b f hf R' hR').symm.le
  have slf : (R : Set W) ⊆ (R' : Set W) := jc2
  change arR slf q ≫
      arR sld q ≫
        (a45 f hf S' q).hom ≫
          aJr S' q =
    arR hRi q ≫
      (a45 f hf S q).hom ≫
        aJr S q
  have hleft : arR slf q ≫
      arR sld q =
      arR
        (hRi.trans (image_mono slb)) q := by
    rw [c6T]
  have alR := emg e9N q
  rw [← Category.assoc, hleft]
  rw [← c6T hRi (image_mono slb) q]
  rw [Category.assoc, jcW_assoc f hf e9N q,
    alR]
end Poincare.Topology
end
end
section
noncomputable section
open CategoryTheory Limits HomologicalComplex Metric Set TopologicalSpace
namespace Poincare.Topology
private abbrev E := Qb Real (Fin 3)
variable (hD : ∀ L : Set E, Qp L → aTK L 3)
  (omega : ∀ x : E, aiG ({x} : Set E) 3)
  (hlocal : ∀ x : E, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
    ∃ b : aiG U 3,
      ∀ y : E, ∀ hy : y ∈ U,
        ahH (singleton_subset_iff.mpr hy) 3 b = omega y)
theorem aeTN :
    Epi (bJW hD omega hlocal) :=
  (cJA E 2 (by decide)).epi _
theorem aeTP :
    IsIso (a7q hD omega hlocal) := by
  have hS := skD 2 (by decide)
  have hT := cJA E 1 (by decide)
  let : Mono (a7q hD omega hlocal) := hS.mono _
  let : Epi (a7q hD omega hlocal) := hT.epi _
  exact isIso_of_mono_of_epi _
theorem aeTR
    (hgen : ∃ e : Int ≃ₗ[Int] aiG ({0} : Set E) 3,
      e 1 = omega 0) :
    IsIso (beP hD omega hlocal) := by
  let K := fBW 1
  have h0 : (0 : E) ∈ (K : Set E) := mem_closedBall_self (by norm_num)
  let r := ahH (singleton_subset_iff.mpr h0) 3
  let : IsIso r := i5e
    (closedBall (0 : E) 1) (isCompact_closedBall _ _) (convex_closedBall _ _) 0 h0 3
  obtain ⟨e, he⟩ := hgen
  let eK : Int ≃ₗ[Int] aiG (K : Set E) 3 :=
    e.trans (asIso r).symm.toLinearEquiv
  have heK : eK 1 = aBO hD omega K hlocal := by
    apply (ModuleCat.mono_iff_injective r).mp inferInstance
    change r ((asIso r).inv (e 1)) =
      ahH (singleton_subset_iff.mpr h0) 3
        (aBO hD omega K hlocal)
    rw [g1J hD omega K hlocal 0 h0, he]
    exact (asIso r).inv_hom_id_apply _
  let ev : aRE (K : Set E) 3 ≃ₗ[Int] ULift Int :=
    (nJu 1 (by norm_num)).trans
      ((LinearEquiv.arrowCongr eK.symm (LinearEquiv.refl Int (ULift Int))).trans
        (LinearMap.ringLmapEquivSelf Int Int (ULift Int)))
  have hev (phi : aRE (K : Set E) 3) :
      ev phi = e78 (bpK (K : Set E)) 3
        (aBO hD omega K hlocal) phi := by
    change nJu 1 (by norm_num) phi (eK 1) = _
    exact (aeQY 1 (by norm_num)
      phi (eK 1)).trans (congrArg
        (fun a => e78 (bpK (K : Set E)) 3 a phi)
          heK)
  have hcomp : aJr K 3 ≫
      beP hD omega hlocal ≫ bjZ E =
        ModuleCat.ofHom ev.toLinearMap := by
    rw [sla_assoc]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro phi
    change bjZ E
      (cxQ (K : Set E)ᶜ
        (aBO hD omega K hlocal) phi) = ev phi
    rw [aeT1, hev]
  let := skC 1 (by norm_num) 3
  let := dLJ E
  have hi : IsIso (ModuleCat.ofHom ev.toLinearMap) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr ev.bijective
  have hi' : IsIso (aJr K 3 ≫
      beP hD omega hlocal ≫ bjZ E) :=
    hcomp.symm ▸ hi
  let := hi'
  have hright : IsIso (beP hD omega hlocal ≫
      bjZ E) :=
    IsIso.of_isIso_comp_left (aJr K 3) _
  let := hright
  exact IsIso.of_isIso_comp_right (beP hD omega hlocal)
    (bjZ E)
end Poincare.Topology
end
end
section
noncomputable section
open Set TopologicalSpace
universe u
namespace Poincare.Topology
theorem an8
    {Y : Type u} [Qc Y] [T2Space Y]
    (U : Set Y) (hDY : ∀ L : Set Y, Qp L →
    _root_.Poincare.Topology.aTK L 3) (hU : IsOpen U) :
    ∀ L : Set U, Qp L → _root_.Poincare.Topology.aTK L 3 :=
  _root_.Poincare.Topology.aeSB hDY
    (_root_.Poincare.Topology.bsi U)
    (_root_.Poincare.Topology.d2g U hU)
def akm
    {Y : Type u} [Qc Y] [T2Space Y] {U : Set Y}
    [LocallyCompactSpace U] (hU : IsOpen U)
    (ade : ∀ y : Y,
      _root_.Poincare.Topology.aiG ({y} : Set Y) 3) :
    ∀ x : U, _root_.Poincare.Topology.aiG ({x} : Set U) 3 :=
  _root_.Poincare.Topology.bNV
    (_root_.Poincare.Topology.bsi U)
    (_root_.Poincare.Topology.d2g U hU) ade
theorem an9
    {Y : Type u} [Qc Y] [T2Space Y] {U : Set Y}
    [LocallyCompactSpace U] (hU : IsOpen U)
    (ade : ∀ y : Y,
      _root_.Poincare.Topology.aiG ({y} : Set Y) 3)
    (alY : ∀ y : Y, ∃ B : Set Y, IsOpen B ∧ y ∈ B ∧
      ∃ c : _root_.Poincare.Topology.aiG B 3,
        ∀ z : Y, ∀ hz : z ∈ B,
        _root_.Poincare.Topology.ahH
          (singleton_subset_iff.mpr hz) 3 c = ade z) :
    ∀ x : U, ∃ W : Set U, IsOpen W ∧ x ∈ W ∧
      ∃ c : _root_.Poincare.Topology.aiG W 3,
        ∀ z : U, ∀ hz : z ∈ W,
        _root_.Poincare.Topology.ahH
          (singleton_subset_iff.mpr hz) 3 c =
          akm hU ade z :=
  _root_.Poincare.Topology.ntG
    (_root_.Poincare.Topology.bsi U)
    (_root_.Poincare.Topology.d2g U hU)
    ade alY
end Poincare.Topology
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory HomologicalComplex TopologicalSpace Set
universe u
namespace Poincare.Topology
variable {X Y : Type u} [Qc X] [Qc Y]
  [T2Space X] [T2Space Y] [RegularSpace X] [RegularSpace Y]
variable (hDX : ∀ L : Set X, Qp L → aTK L 3)
  (hDY : ∀ L : Set Y, Qp L → aTK L 3)
  (aln : ∀ x : X, aiG ({x} : Set X) 3)
  (ade : ∀ y : Y, aiG ({y} : Set Y) 3)
  (avN : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
    ∃ b : aiG U 3,
      ∀ y : X, ∀ hy : y ∈ U,
        ahH (singleton_subset_iff.mpr hy) 3 b = aln y)
  (alY : ∀ y : Y, ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧
    ∃ b : aiG U 3,
      ∀ z : Y, ∀ hz : z ∈ U,
        ahH (singleton_subset_iff.mpr hz) 3 b = ade z)
theorem kES
    (f : C(X, Y)) (hf : _root_.Topology.IsOpenEmbedding f)
    (aAg : ∀ K : Compacts X,
      homologyMap (aFZ f hf.injective (K : Set X)) 3
        (aBO hDX aln K avN) =
      aBO hDY ade (K.map f f.continuous) alY) :
    bJW hDX aln avN ≫
        homologyMap (aju.map (TopCat.ofHom f)) 2 =
      aMP f hf 1 ≫
        bJW hDY ade alY := by
  apply eGF 1
  intro K
  apply (cancel_epi (a45 f hf K 1).hom).mp
  simp only [g5h_assoc,
    slW_assoc]
  rw [slW hDY ade alY (K.map f f.continuous)]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro phi
  simp only [ModuleCat.comp_apply]
  change homologyMap (aju.map (TopCat.ofHom f)) 2
      (djn (K : Set X)ᶜ
        (aBO hDX aln K avN)
        (homologyMap (ao1
          (aFZ f hf.injective (K : Set X))) 1 phi)) =
    djn ((K.map f f.continuous : Compacts Y) : Set Y)ᶜ
      (aBO hDY ade (K.map f f.continuous) alY) phi
  have hmap : MapsTo f (K : Set X)ᶜ (f '' (K : Set X))ᶜ := by
    intro x hx
    rintro ⟨y, hy, hxy⟩
    exact hx (hf.injective hxy ▸ hy)
  have hn := aeTb f hmap
    (aBO hDX aln K avN) phi
  have hrel : aqg f hmap =
      aFZ f hf.injective (K : Set X) := rfl
  rw [hrel, aAg K] at hn
  exact hn
theorem fB4
    (f : C(X, Y)) (hf : _root_.Topology.IsOpenEmbedding f)
    (aAg : ∀ K : Compacts X,
      homologyMap (aFZ f hf.injective (K : Set X)) 3
        (aBO hDX aln K avN) =
      aBO hDY ade (K.map f f.continuous) alY) :
    a7q hDX aln avN ≫
        homologyMap (aju.map (TopCat.ofHom f)) 1 =
      aMP f hf 2 ≫
        a7q hDY ade alY := by
  apply eGF 2
  intro K
  apply (cancel_epi (a45 f hf K 2).hom).mp
  simp only [g5h_assoc,
    nJM_assoc]
  rw [nJM hDY ade alY (K.map f f.continuous)]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro phi
  simp only [ModuleCat.comp_apply]
  change homologyMap (aju.map (TopCat.ofHom f)) 1
      (cqC (K : Set X)ᶜ
        (aBO hDX aln K avN)
        (homologyMap (ao1
          (aFZ f hf.injective (K : Set X))) 2 phi)) =
    cqC ((K.map f f.continuous : Compacts Y) : Set Y)ᶜ
      (aBO hDY ade (K.map f f.continuous) alY) phi
  have hmap : MapsTo f (K : Set X)ᶜ (f '' (K : Set X))ᶜ := by
    intro x hx
    rintro ⟨y, hy, hxy⟩
    exact hx (hf.injective hxy ▸ hy)
  have hn := slX f hmap
    (aBO hDX aln K avN) phi
  have hrel : aqg f hmap =
      aFZ f hf.injective (K : Set X) := rfl
  rw [hrel, aAg K] at hn
  exact hn
theorem fB3
    (f : C(X, Y)) (hf : _root_.Topology.IsOpenEmbedding f)
    (aAg : ∀ K : Compacts X,
      homologyMap (aFZ f hf.injective (K : Set X)) 3
        (aBO hDX aln K avN) =
      aBO hDY ade (K.map f f.continuous) alY) :
    beP hDX aln avN ≫
        homologyMap (aju.map (TopCat.ofHom f)) 0 =
      aMP f hf 3 ≫
        beP hDY ade alY := by
  apply eGF 3
  intro K
  apply (cancel_epi (a45 f hf K 3).hom).mp
  simp only [g5h_assoc,
    sla_assoc]
  rw [sla hDY ade alY (K.map f f.continuous)]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro phi
  simp only [ModuleCat.comp_apply]
  change homologyMap (aju.map (TopCat.ofHom f)) 0
      (cxQ (K : Set X)ᶜ
        (aBO hDX aln K avN)
        (homologyMap (ao1
          (aFZ f hf.injective (K : Set X))) 3 phi)) =
    cxQ ((K.map f f.continuous : Compacts Y) : Set Y)ᶜ
      (aBO hDY ade (K.map f f.continuous) alY) phi
  have hmap : MapsTo f (K : Set X)ᶜ (f '' (K : Set X))ᶜ := by
    intro x hx
    rintro ⟨y, hy, hxy⟩
    exact hx (hf.injective hxy ▸ hy)
  have hn := slQ f hmap
    (aBO hDX aln K avN) phi
  have hrel : aqg f hmap =
      aFZ f hf.injective (K : Set X) := rfl
  rw [hrel, aAg K] at hn
  exact hn
end Poincare.Topology
end
end
section
set_option autoImplicit true
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter
open scoped Topology ENNReal NNReal BigOperators
open Poincare.Analysis.Sobolev.Weak
namespace Poincare.Analysis.Elliptic
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
theorem aem8
    {O U : Set E} (hO : IsOpen O) (hU : IsOpen U) (hUO : U ⊆ O)
    [IsFiniteMeasure (volume.restrict O)] [IsFiniteMeasure (volume.restrict U)]
    {u : ℕ → E → ℝ} {F : ℕ → Fin d → E → ℝ} {f : ℕ → E → ℝ}
    {A : ℕ → E → Fin d → Fin d → ℝ} {L : ℝ≥0} {c C D : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hu : ∀ k, Qz L (u k) O)
    (huc : UniformCauchySeqOn u atTop O) (hAc : UniformCauchySeqOn A atTop O)
    (hF : ∀ k i, MemLp (F k i) 2 (volume.restrict O))
    (hf : ∀ k, MemLp (f k) 2 (volume.restrict O))
    (hfC : ∀ k x, x ∈ O → |f k x| ≤ C)
    (hFC : ∀ k i x, x ∈ O → |F k i x| ≤ C)
    (hell : ∀ k x, x ∈ O → ∀ w : Fin d → ℝ,
      c * ∑ i, (w i) ^ 2 ≤ ∑ i, ∑ j, A k x i j * w j * w i)
    (g3X : ∀ k x, x ∈ O → ∀ i, F k i x =
      -(∑ j, A k x i j * fderiv ℝ (u k) x (EuclideanSpace.single j 1)))
    (hle : ∀ k (ψ : E → ℝ), Qx ℝ (⊤ : ℕ∞) ψ → Qs ψ →
      tsupport ψ ⊆ O → (∀ x, 0 ≤ ψ x) →
      (∫ x in O, ∑ i, F k i x * fderiv ℝ ψ x (EuclideanSpace.single i 1)) ≤
        ∫ x in O, f k x * ψ x)
    {φ : E → ℝ} (hφ : Qx ℝ (⊤ : ℕ∞) φ) (hφc : Qs φ)
    (hφO : tsupport φ ⊆ O) (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1)
    (hφU : ∀ x ∈ U, φ x = 1)
    (hdφ : ∀ i x, x ∈ O → |fderiv ℝ φ x (EuclideanSpace.single i 1)| ≤ D)
    (i : Fin d) :
    CauchySeq (fun k => c6H hU ((hu k).mono hUO) i) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  let B := (4 * C * (1 + (d : ℝ) * D) + (d : ℝ) ^ 2 * (2 * (L : ℝ) ^ 2)) *
    volume.real O
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  let η := c * ε ^ 2 / (B + 1)
  have hη : 0 < η := by dsimp only [η]; positivity
  have b8W : η * (B + 1) = c * ε ^ 2 :=
    div_mul_cancel₀ _ (by positivity : B + 1 ≠ 0)
  have cQ : η * B < c * ε ^ 2 := by nlinarith
  obtain ⟨Nu, hNu⟩ := Metric.uniformCauchySeqOn_iff.mp huc η hη
  obtain ⟨NA, hNA⟩ := Metric.uniformCauchySeqOn_iff.mp hAc η hη
  refine ⟨max Nu NA, fun m hm n hn => ?_⟩
  have hmU : Nu ≤ m := le_trans (le_max_left _ _) hm
  have hnU : Nu ≤ n := le_trans (le_max_left _ _) hn
  have hmA : NA ≤ m := le_trans (le_max_right _ _) hm
  have hnA : NA ≤ n := le_trans (le_max_right _ _) hn
  have zL : ∀ x ∈ O, |u m x - u n x| ≤ (⟨η, hη.le⟩ : ℝ≥0) := by
    intro x hx
    exact (Real.dist_eq _ _ ▸ hNu m hmU n hnU x hx).le
  have hcoeff : ∀ x ∈ O, ∀ j k, |A m x j k - A n x j k| ≤ η := by
    intro x hx j k
    rw [← Real.dist_eq]
    exact ((dist_le_pi_dist (A m x j) (A n x j) k).trans
      (dist_le_pi_dist (A m x) (A n x) j)).trans (hNA m hmA n hnA x hx).le
  have hp : MemLp φ ∞ (volume.restrict O) :=
    (hφ.continuous.memLp_of_hasCompactSupport hφc).restrict O
  have zQ := aem2 hO (hF m) (hF n) (hu m) (hu n)
    hp (fun x _ => hφ0 x) (fun x _ => hφ1 x) hη.le hcoeff (hell m) (g3X m) (g3X n)
  have aqc := aenh hO (hF m) (hF n) (hf m) (hf n)
    (hle m) (hle n) (hu m) (hu n) zL hφ hφc hφO hφ0 hφ1 hC hD
    (hfC m) (hfC n) (hFC m) (hFC n) hdφ
  let q := fun x => φ x * ∑ j,
    (fderiv ℝ (u m) x (EuclideanSpace.single j 1) -
      fderiv ℝ (u n) x (EuclideanSpace.single j 1)) ^ 2
  have hq : MemLp q ∞ (volume.restrict O) := by
    have hsum : MemLp (fun x => ∑ j,
        (fderiv ℝ (u m) x (EuclideanSpace.single j 1) -
          fderiv ℝ (u n) x (EuclideanSpace.single j 1)) ^ 2) ∞ (volume.restrict O) := by
      apply memLp_finsetSum
      intro j _
      have hd := (b0L hO (hu m)
        (EuclideanSpace.single j 1)).sub
        (b0L hO (hu n) (EuclideanSpace.single j 1))
      simpa only [pow_two, Pi.sub_apply] using hd.mul' (r := ∞) hd
    exact hsum.mul' hp
  have hnorm : ‖c6H hU ((hu m).mono hUO) i -
      c6H hU ((hu n).mono hUO) i‖ ^ 2 ≤ ∫ x in O, q x := by
    apply aenf hU.measurableSet hO.measurableSet hUO
      _ _ (hq.integrable le_top)
    · intro x _
      exact mul_nonneg (hφ0 x) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    · intro x hx
      dsimp only [q]
      rw [hφU x hx, one_mul]
      exact Finset.single_le_sum (f := fun j =>
        (fderiv ℝ (u m) x (EuclideanSpace.single j 1) -
          fderiv ℝ (u n) x (EuclideanSpace.single j 1)) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have hsq : c * ‖c6H hU ((hu m).mono hUO) i -
      c6H hU ((hu n).mono hUO) i‖ ^ 2 ≤ η * B := by
    have hmul := mul_le_mul_of_nonneg_left hnorm hc.le
    change c * (∫ x in O, q x) ≤ _ at zQ
    have he := zQ.trans (add_le_add aqc le_rfl)
    change c * (∫ x in O, q x) ≤ 4 * η * C * (1 + (d : ℝ) * D) * volume.real O +
      (d : ℝ) ^ 2 * η * (2 * (L : ℝ) ^ 2) * volume.real O at he
    have halg : 4 * η * C * (1 + (d : ℝ) * D) * volume.real O +
        (d : ℝ) ^ 2 * η * (2 * (L : ℝ) ^ 2) * volume.real O = η * B := by
      dsimp only [B]
      ring
    rw [halg] at he
    exact hmul.trans he
  rw [dist_eq_norm]
  have gue := hsq.trans_lt cQ
  have aeni := (mul_lt_mul_iff_right₀ hc).mp gue
  nlinarith only [aeni, hε, norm_nonneg (c6H hU ((hu m).mono hUO) i -
    c6H hU ((hu n).mono hUO) i)]
end Poincare.Analysis.Elliptic
end
end
section
set_option autoImplicit true
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter
open scoped Topology ENNReal NNReal BigOperators
open Poincare.Analysis.Sobolev.Weak
namespace Poincare.Analysis.Elliptic
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
theorem sdz
    {O : Set E} (hO : IsOpen O) {u : E → ℝ} {L : ℝ≥0}
    (hu : Qz L u O) (i : Fin d) :
    aaK i (fun x => fderiv ℝ u x (EuclideanSpace.single i 1)) u O := by
  obtain ⟨v, hv, heq⟩ := hu.extend_real
  have hae : (fun x => lineDeriv ℝ v x (EuclideanSpace.single i 1)) =ᵐ[volume.restrict O]
      fun x => fderiv ℝ u x (EuclideanSpace.single i 1) := by
    filter_upwards [ae_restrict_mem hO.measurableSet,
      ae_restrict_of_ae (hv.ae_differentiableAt (μ := volume))] with x hx hdx
    have iJ : u =ᶠ[𝓝 x] v := by
      filter_upwards [hO.mem_nhds hx] with y hy
      exact heq hy
    rw [hdx.lineDeriv_eq_fderiv, iJ.fderiv_eq]
  intro φ hφ hc hs
  calc
    (∫ x in O, u x * fderiv ℝ φ x (EuclideanSpace.single i 1)) =
        ∫ x in O, v x * fderiv ℝ φ x (EuclideanSpace.single i 1) := by
      apply setIntegral_congr_fun hO.measurableSet
      intro x hx
      dsimp only
      rw [heq hx]
    _ = -(∫ x in O, lineDeriv ℝ v x (EuclideanSpace.single i 1) * φ x) :=
      gup hv i φ hφ hc hs
    _ = -(∫ x in O, fderiv ℝ u x (EuclideanSpace.single i 1) * φ x) := by
      congr 1
      apply integral_congr_ae
      filter_upwards [hae] with x hx
      rw [hx]
theorem nEx
    {O : Set E} {u : ℕ → E → ℝ} {v : E → ℝ} {L : ℝ≥0}
    (hu : ∀ k, Qz L (u k) O)
    (hv : Qw u v atTop O) : Qz L v O := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  exact le_of_tendsto ((hv.tendsto_at hx).dist (hv.tendsto_at hy))
    (Eventually.of_forall fun k => (hu k).dist_le_mul x hx y hy)
theorem aenj
    {X : Type*} [Qm X] {μ : Measure X} {O : Set X}
    (hO : MeasurableSet O) [IsFiniteMeasure (μ.restrict O)]
    {u : ℕ → X → ℝ} {v : X → ℝ}
    (hu : ∀ k, MemLp (u k) 2 (μ.restrict O)) (hv : MemLp v 2 (μ.restrict O))
    (hlim : Qw u v atTop O) :
    Tendsto (fun k => (hu k).toLp (u k)) atTop (𝓝 (hv.toLp v)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨a, ha, cQ⟩ := exists_pos_mul_lt (sq_pos_of_pos hε) (μ.real O + 1)
  let δ := min 1 a
  have hδ : 0 < δ := lt_min (by norm_num) ha
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδa : δ ≤ a := min_le_right _ _
  have g7h : δ ^ 2 ≤ δ := by nlinarith
  have hbound : δ ^ 2 * μ.real O < ε ^ 2 := by
    calc
      _ ≤ δ * μ.real O := mul_le_mul_of_nonneg_right g7h (measureReal_nonneg)
      _ ≤ a * (μ.real O + 1) := by gcongr; linarith
      _ < _ := by simpa only [mul_comm] using cQ
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlim δ hδ] with k hk
  have aek : Integrable (fun x => (u k x - v x) ^ 2) (μ.restrict O) :=
    (memLp_two_iff_integrable_sq ((hu k).sub hv).aestronglyMeasurable).mp ((hu k).sub hv)
  have hI : (∫ x in O, (u k x - v x) ^ 2 ∂μ) ≤ δ ^ 2 * μ.real O := by
    have h := integral_mono_ae aek (integrable_const (δ ^ 2)) ?_
    · simpa only [integral_const, smul_eq_mul, measureReal_restrict_apply_univ,
        mul_comm] using h
    · filter_upwards [ae_restrict_mem hO] with x hx
      have h := hk x hx
      rw [Real.dist_eq, abs_sub_comm] at h
      nlinarith [sq_abs (u k x - v x), abs_nonneg (u k x - v x)]
  rw [dist_eq_norm]
  have hsq := (nEB (hu k) hv).trans_le hI
  have hs := hsq.trans_lt hbound
  nlinarith only [hs, hε, norm_nonneg ((hu k).toLp (u k) - hv.toLp v)]
theorem aem9
    {O : Set E} (hO : IsOpen O) [IsFiniteMeasure (volume.restrict O)]
    {u : ℕ → E → ℝ} {v : E → ℝ} {L : ℝ≥0}
    (hu : ∀ k, Qz L (u k) O) (hv : Qz L v O)
    (bVV : ∀ k, MemLp (u k) 2 (volume.restrict O)) (cYm : MemLp v 2 (volume.restrict O))
    (hlim : Qw u v atTop O) (i : Fin d)
    (hXl : CauchySeq (fun k => c6H hO (hu k) i)) :
    Tendsto (fun k => c6H hO (hu k) i) atTop
      (𝓝 (c6H hO hv i)) := by
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hXl
  have bDo := aenj hO.measurableSet bVV cYm hlim
  have aaj : aaK i g v O := by
    have h := kKO i bDo hg ?_
    · intro φ hφ hc hs
      calc
        (∫ x in O, v x * fderiv ℝ φ x (EuclideanSpace.single i 1)) =
            ∫ x in O, cYm.toLp v x * fderiv ℝ φ x (EuclideanSpace.single i 1) := by
          apply integral_congr_ae
          filter_upwards [cYm.coeFn_toLp] with x hx
          rw [hx]
        _ = -(∫ x in O, g x * φ x) := h φ hφ hc hs
    · intro k φ hφ hc hs
      calc
        (∫ x in O, (bVV k).toLp (u k) x * fderiv ℝ φ x (EuclideanSpace.single i 1)) =
            ∫ x in O, u k x * fderiv ℝ φ x (EuclideanSpace.single i 1) := by
          apply integral_congr_ae
          filter_upwards [(bVV k).coeFn_toLp] with x hx
          rw [hx]
        _ = -(∫ x in O, fderiv ℝ (u k) x (EuclideanSpace.single i 1) * φ x) :=
          sdz hO (hu k) i φ hφ hc hs
        _ = -(∫ x in O, c6H hO (hu k) i x * φ x) := by
          congr 1
          apply integral_congr_ae
          filter_upwards [sdx hO (hu k) i] with x hx
          rw [hx]
  have adD := sdz hO hv i
  have heq := aaj.ae_eq hO adD
    ((Lp.memLp g).integrable (by norm_num)).locallyIntegrable
    ((b0L hO hv _).integrable le_top).locallyIntegrable
  have hgEq : g = c6H hO hv i :=
    Lp.ext (heq.trans (sdx hO hv i).symm)
  exact hgEq ▸ hg
end Poincare.Analysis.Elliptic
end
end
section
set_option autoImplicit true
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal ContDiff
open Poincare.Analysis.Sobolev
open Poincare.Analysis.Sobolev.aOi
open Poincare.Analysis.Elliptic.Iteration
namespace Poincare.Analysis.Elliptic.aXR
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
theorem aenY
    [NeZero d] {Ω V W : Set E} (B : apg d Ω)
    (hV : IsOpen V) (hVc : Qp (closure V)) (hVΩ : closure V ⊆ Ω)
    (hW : IsOpen W) (hWc : Qp (closure W)) (hWV : closure W ⊆ V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u f : E → ℝ}, Qx ℝ ∞ u →
      MemLp f 2 (volume.restrict V) →
      (∀ φ : E → ℝ, Qx ℝ ∞ φ → Qs φ → tsupport φ ⊆ V →
        (∫ x in V, B.aT5 u φ x) = ∫ x in V, f x * φ x) →
      avl 2 W 2 u ≤ ENNReal.ofReal C *
        (avl 2 V 0 u + avl 2 V 0 f) := by
  obtain ⟨H, hH, bpX⟩ := aeny B hV hVc hVΩ hW hWc hWV
  refine ⟨((1 + d * (1 + d) : ℕ) : ℝ) * Real.sqrt H, by positivity, ?_⟩
  intro u f hu hf heq
  have hum : MemLp u 2 (volume.restrict V) :=
    (d1Y hu.continuous hVc).mono_measure
      (Measure.restrict_mono subset_closure le_rfl)
  have hlocal {g : E → ℝ} (hg : Qt g) : MemLp g 2 (volume.restrict W) :=
    (d1Y hg hWc).mono_measure
      (Measure.restrict_mono subset_closure le_rfl)
  have huW := hlocal hu.continuous
  have hpW (i : Fin d) := hlocal (aF7 hu i).continuous
  have nEI (i k : Fin d) := hlocal (aF7 (aF7 hu i) k).continuous
  have aen1 : Integrable (fun x => ∑ i : Fin d, (aeK i u x) ^ 2)
      (volume.restrict W) := integrable_finsetSum _ (fun i _ => (hpW i).integrable_sq)
  have aen2 : Integrable
      (fun x => ∑ k : Fin d, ∑ i : Fin d, (aeK k (aeK i u) x) ^ 2)
      (volume.restrict W) :=
    integrable_finsetSum _ (fun k _ => integrable_finsetSum _
      (fun i _ => (nEI i k).integrable_sq))
  have zQ := bpX hu hf heq
  have afHW : 0 ≤ ∫ x in W, u x ^ 2 := integral_nonneg (fun x => sq_nonneg (u x))
  have afHX : 0 ≤ ∫ x in W, ∑ i : Fin d, (aeK i u x) ^ 2 :=
    integral_nonneg (fun x => Finset.sum_nonneg (fun i _ => sq_nonneg _))
  have afHY : 0 ≤ ∫ x in W, ∑ k : Fin d, ∑ i : Fin d,
      (aeK k (aeK i u) x) ^ 2 :=
    integral_nonneg (fun x => Finset.sum_nonneg (fun k _ =>
      Finset.sum_nonneg (fun i _ => sq_nonneg _)))
  let T : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt H) *
    (avl 2 V 0 u + avl 2 V 0 f)
  have c8K : avl 2 W 0 u ≤ T := by
    simp only [T, elV]
    apply kCN hum hf huW hH
    linarith
  have aen3 (i : Fin d) : avl 2 W 0 (aeK i u) ≤ T := by
    simp only [T, elV]
    apply kCN hum hf (hpW i) hH
    have hterm : (∫ x in W, (aeK i u x) ^ 2) ≤
        ∫ x in W, ∑ j : Fin d, (aeK j u x) ^ 2 := by
      apply integral_mono (hpW i).integrable_sq aen1
      intro x
      exact Finset.single_le_sum (s := Finset.univ)
        (f := fun j : Fin d => (aeK j u x) ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    linarith
  have aen4 (i k : Fin d) :
      avl 2 W 0 (aeK k (aeK i u)) ≤ T := by
    simp only [T, elV]
    apply kCN hum hf (nEI i k) hH
    have hterm : (∫ x in W, (aeK k (aeK i u) x) ^ 2) ≤
        ∫ x in W, ∑ l : Fin d, ∑ j : Fin d, (aeK l (aeK j u) x) ^ 2 := by
      apply integral_mono (nEI i k).integrable_sq aen2
      intro x
      have hi := Finset.single_le_sum (s := Finset.univ)
        (f := fun j : Fin d => (aeK k (aeK j u) x) ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      have hk := Finset.single_le_sum (s := Finset.univ)
        (f := fun l : Fin d => ∑ j : Fin d, (aeK l (aeK j u) x) ^ 2)
        (fun l _ => Finset.sum_nonneg (fun j _ => sq_nonneg _)) (Finset.mem_univ k)
      simpa only [Finset.sum_apply] using hi.trans hk
    linarith
  have aen5 (i : Fin d) :
      avl 2 W 1 (aeK i u) ≤ T + ∑ _k : Fin d, T := by
    apply (kCM (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      0 (aF7 hu i)).trans
    exact add_le_add (aen3 i) (Finset.sum_le_sum (fun k _ => aen4 i k))
  calc
    avl 2 W 2 u ≤ avl 2 W 0 u +
        ∑ i : Fin d, avl 2 W 1 (aeK i u) :=
      kCM (by norm_num : (1 : ℝ≥0∞) ≤ 2) 1 hu
    _ ≤ T + ∑ _i : Fin d, (T + ∑ _k : Fin d, T) :=
      add_le_add c8K (Finset.sum_le_sum (fun i _ => aen5 i))
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, T,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      push_cast
      ring
end Poincare.Analysis.Elliptic.aXR
end
end
section
set_option autoImplicit true
noncomputable section
namespace Poincare.ODE
open Set
open scoped ContDiff
variable {E : Type*} [Qi E] [Qo ℝ E]
  [FiniteDimensional ℝ E]
theorem aexH
    {U K : Set E} (hU : IsOpen U) (hK : Qp K) (hKU : K ⊆ U)
    {F : E → E} (hF : Qh ℝ ∞ F U) {x : E} (hx : x ∈ K)
    {T : ℝ} (hT : 0 ≤ T)
    (abP : ∀ t ∈ Icc 0 T, ∀ γ : ℝ → E, γ 0 = x →
      (∀ r ∈ Icc 0 t, γ r ∈ U ∧
        Qr γ (F (γ r)) (Icc 0 t) r) → γ t ∈ K) :
    ∃ γ : ℝ → E, γ 0 = x ∧
      ∀ t ∈ Icc 0 T, γ t ∈ U ∧ Qr γ (F (γ t)) (Icc 0 T) t := by
  obtain ⟨δ, hδ, hlocal⟩ := aexX hU hK hKU hF
  obtain ⟨N, hN⟩ := exists_nat_gt (T / δ)
  have aF8 : (0 : ℝ) < N := lt_of_le_of_lt (div_nonneg hT hδ.le) hN
  let d : ℝ := T / N
  let s : ℕ → ℝ := fun i => i * d
  have hd : 0 ≤ d := div_nonneg hT aF8.le
  have cQ : d < δ := by
    apply (div_lt_iff₀ aF8).2
    have := (div_lt_iff₀ hδ).mp hN
    nlinarith
  have hs0 : s 0 = 0 := by simp [s]
  have hsN : s N = T := by dsimp [s, d]; field_simp
  have bz1 (i : ℕ) : 0 ≤ s i := mul_nonneg (Nat.cast_nonneg i) hd
  have d3s (i : ℕ) : s (i + 1) = s i + d := by dsimp [s]; push_cast; ring
  have nqr (i : ℕ) : s i ≤ s (i + 1) := by rw [d3s]; linarith
  have hsle (i : ℕ) (hi : i ≤ N) : s i ≤ T := by
    rw [← hsN]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hd
  have ahM : Icc 0 d ⊆ Ioo (-δ) δ :=
    fun t ht => ⟨by linarith [ht.1], ht.2.trans_lt cQ⟩
  have aux : ∀ i, i ≤ N → ∃ γ : ℝ → E, γ 0 = x ∧
      ∀ t ∈ Icc 0 (s i), γ t ∈ U ∧
        Qr γ (F (γ t)) (Icc 0 (s i)) t := by
    intro i
    induction i with
    | zero =>
      intro _
      obtain ⟨γ, oC, hγ⟩ := hlocal x hx
      refine ⟨γ, oC, ?_⟩
      intro t ht
      have ht0 : t = 0 := by rw [hs0] at ht; exact le_antisymm ht.2 ht.1
      subst t
      exact ⟨by simpa only [oC] using hKU hx,
        (hγ 0 ⟨by linarith, hδ⟩).2.hasDerivWithinAt⟩
    | succ i ih =>
      intro hi
      obtain ⟨γ₁, oC, hγ₁⟩ := ih (Nat.le_of_succ_le hi)
      have aexY := abP (s i) ⟨bz1 i, hsle i (Nat.le_of_succ_le hi)⟩
        γ₁ oC hγ₁
      obtain ⟨β, hβ0, hβ⟩ := hlocal (γ₁ (s i)) aexY
      let γ₂ : ℝ → E := fun t => β (t - s i)
      have hjoin : γ₂ (s i) = γ₁ (s i) := by simp only [γ₂, sub_self, hβ0]
      have hγ₂ : ∀ t ∈ Icc (s i) (s (i + 1)), γ₂ t ∈ U ∧
          Qj γ₂ (F (γ₂ t)) t := by
        intro t ht
        have hr : t - s i ∈ Icc 0 d := by
          rw [d3s] at ht
          constructor <;> linarith [ht.1, ht.2]
        refine ⟨(hβ _ (ahM hr)).1, ?_⟩
        simpa only [γ₂, one_smul, Function.comp_def, id_eq] using
          (hβ _ (ahM hr)).2.scomp t ((hasDerivAt_id t).sub_const (s i))
      let γ : ℝ → E := fun t => if t ≤ s i then γ₁ t else γ₂ t
      have hγd := nFX (bz1 i) (nqr i)
        (fun t ht => (hγ₁ t ht).2)
        (fun t ht => (hγ₂ t ht).2.hasDerivWithinAt) hjoin
      refine ⟨γ, by simpa only [γ, if_pos (bz1 i)] using oC, ?_⟩
      intro t ht
      refine ⟨?_, hγd t ht⟩
      by_cases hti : t ≤ s i
      · simpa only [γ, if_pos hti] using (hγ₁ t ⟨ht.1, hti⟩).1
      · simpa only [γ, if_neg hti] using (hγ₂ t ⟨le_of_not_ge hti, ht.2⟩).1
  simpa only [hsN] using aux N le_rfl
end Poincare.ODE
end
end
section
set_option autoImplicit true
noncomputable section
namespace Poincare.ODE
open Set Filter
open scoped ContDiff _root_.Topology
variable {E : Type*} [Qi E] [Qo ℝ E]
theorem aex2
    {U : Set E} (hU : IsOpen U) {F : E → E} (hF : Qh ℝ ∞ F U)
    {J₁ J₂ : Set ℝ} (hJ₁ : IsOpen J₁) (hJ₂ : IsOpen J₂)
    (hc₁ : Convex ℝ J₁) (hc₂ : Convex ℝ J₂) {α β : ℝ → E}
    (hα : ∀ t ∈ J₁, α t ∈ U ∧ Qj α (F (α t)) t)
    (hβ : ∀ t ∈ J₂, β t ∈ U ∧ Qj β (F (β t)) t)
    {a : ℝ} (ha : a ∈ J₁ ∩ J₂) (hjoin : α a = β a) :
    ∃ γ : ℝ → E, EqOn γ α J₁ ∧ EqOn γ β J₂ ∧
      ∀ t ∈ J₁ ∪ J₂, γ t ∈ U ∧ Qj γ (F (γ t)) t := by
  classical
  have hagree := dsG hU hF (hJ₁.inter hJ₂)
    (hc₁.inter hc₂).isPreconnected (fun t ht => hα t ht.1)
    (fun t ht => hβ t ht.2) ha hjoin
  let γ : ℝ → E := fun t => if t ∈ J₁ then α t else β t
  have heq₁ : EqOn γ α J₁ := fun t ht => if_pos ht
  have heq₂ : EqOn γ β J₂ := by
    intro t ht
    by_cases ht₁ : t ∈ J₁
    · exact (if_pos ht₁).trans (hagree ⟨ht₁, ht⟩)
    · exact if_neg ht₁
  refine ⟨γ, heq₁, heq₂, ?_⟩
  intro t ht
  rcases ht with ht | ht
  · have he : γ =ᶠ[𝓝 t] α :=
      Filter.Eventually.mono (hJ₁.mem_nhds ht) fun _ hs => heq₁ hs
    rw [heq₁ ht]
    exact ⟨(hα t ht).1, (hα t ht).2.congr_of_eventuallyEq he⟩
  · have he : γ =ᶠ[𝓝 t] β :=
      Filter.Eventually.mono (hJ₂.mem_nhds ht) fun _ hs => heq₂ hs
    rw [heq₂ ht]
    exact ⟨(hβ t ht).1, (hβ t ht).2.congr_of_eventuallyEq he⟩
theorem aexZ
    {U K : Set E} (hU : IsOpen U) {F : E → E} (hF : Qh ℝ ∞ F U)
    {x : E}
    (hfinite : ∀ k : ℕ, ∃ δ > 0, ∃ α : ℝ → E, α 0 = x ∧
      (∀ t ∈ Ioo (-δ) ((k : ℝ) + 1 + δ), α t ∈ U ∧ Qj α (F (α t)) t) ∧
      ∀ t ∈ Icc 0 ((k : ℝ) + 1), α t ∈ K) :
    ∃ δ > 0, ∃ γ : ℝ → E, γ 0 = x ∧
      (∀ t ∈ Ioi (-δ), γ t ∈ U ∧ Qj γ (F (γ t)) t) ∧
      ∀ t : ℝ, 0 ≤ t → γ t ∈ K := by
  choose δ hδ α oC hα hK using hfinite
  have hagree (i j : ℕ) : EqOn (α i) (α j)
      (Ioo (-min (δ i) (δ j)) (min ((i : ℝ) + 1) ((j : ℝ) + 1))) := by
    apply dsG hU hF isOpen_Ioo (convex_Ioo _ _).isPreconnected
      (fun t ht => hα i t ⟨by linarith [min_le_left (δ i) (δ j), ht.1],
        by linarith [min_le_left ((i : ℝ) + 1) ((j : ℝ) + 1), ht.2, hδ i]⟩)
      (fun t ht => hα j t ⟨by linarith [min_le_right (δ i) (δ j), ht.1],
        by linarith [min_le_right ((i : ℝ) + 1) ((j : ℝ) + 1), ht.2, hδ j]⟩)
      (a := 0)
    · exact ⟨neg_neg_of_pos (lt_min (hδ i) (hδ j)),
        lt_min (by positivity) (by positivity)⟩
    · rw [oC i, oC j]
  let γ : ℝ → E := fun t => if t < 0 then α 0 t else α ⌈t⌉₊ t
  have heq (k : ℕ) : EqOn γ (α k)
      (Ioo (-min (δ 0) (δ k)) ((k : ℝ) + 1)) := by
    intro t ht
    dsimp [γ]
    split_ifs with ht0
    · exact hagree 0 k ⟨ht.1, lt_min (by simpa using ht0.trans (by norm_num : (0 : ℝ) < 1)) ht.2⟩
    · have ht0' : 0 ≤ t := le_of_not_gt ht0
      exact hagree ⌈t⌉₊ k ⟨by linarith [lt_min (hδ ⌈t⌉₊) (hδ k)],
        lt_min (by linarith [Nat.le_ceil t]) ht.2⟩
  refine ⟨δ 0, hδ 0, γ, ?_, ?_, ?_⟩
  · simp [γ, oC]
  · intro t ht
    by_cases ht0 : t < 0
    · have iJ : γ =ᶠ[𝓝 t] α 0 := by
        filter_upwards [isOpen_Iio.mem_nhds ht0] with s hs
        exact if_pos hs
      have hd := hα 0 t ⟨ht, by simpa using ht0.trans (by linarith [hδ 0] : (0 : ℝ) < 1 + δ 0)⟩
      rw [iJ.self_of_nhds]
      exact ⟨hd.1, hd.2.congr_of_eventuallyEq iJ⟩
    · have ht0' : 0 ≤ t := le_of_not_gt ht0
      have htI : t ∈ Ioo (-min (δ 0) (δ ⌈t⌉₊)) ((⌈t⌉₊ : ℝ) + 1) :=
        ⟨by linarith [lt_min (hδ 0) (hδ ⌈t⌉₊)], by linarith [Nat.le_ceil t]⟩
      have iJ : γ =ᶠ[𝓝 t] α ⌈t⌉₊ :=
        Filter.Eventually.mono (isOpen_Ioo.mem_nhds htI) fun _ hs => heq _ hs
      have hd := hα ⌈t⌉₊ t ⟨by linarith [hδ ⌈t⌉₊], by linarith [htI.2, hδ ⌈t⌉₊]⟩
      rw [iJ.self_of_nhds]
      exact ⟨hd.1, hd.2.congr_of_eventuallyEq iJ⟩
  · intro t ht
    rw [show γ t = α ⌈t⌉₊ t from if_neg (not_lt.mpr ht)]
    exact hK _ t ⟨ht, by linarith [Nat.le_ceil t]⟩
end Poincare.ODE
end
end
section
set_option autoImplicit true
noncomputable section
namespace Poincare.ODE.aOT
open Set Filter
open scoped ContDiff _root_.Topology
variable {E : Type*} [Qi E] [Qo ℝ E]
theorem aeFl
    {F : E → E} {U V : Set E} (hU : IsOpen U) (hF : Qh ℝ ∞ F U)
    (hV : IsOpen V) {J₁ J₂ : Set ℝ}
    (hJ₁ : IsOpen J₁) (hJ₂ : IsOpen J₂) (hc₁ : Convex ℝ J₁) (hc₂ : Convex ℝ J₂)
    {Φ₁ Φ₂ : E × ℝ → E}
    (hs₁ : Qh ℝ ∞ Φ₁ (V ×ˢ J₁))
    (hs₂ : Qh ℝ ∞ Φ₂ (V ×ˢ J₂))
    (hd₁ : ∀ y ∈ V, ∀ t ∈ J₁, Φ₁ (y, t) ∈ U ∧
      Qj (fun s => Φ₁ (y, s)) (F (Φ₁ (y, t))) t)
    (hd₂ : ∀ y ∈ V, ∀ t ∈ J₂, Φ₂ (y, t) ∈ U ∧
      Qj (fun s => Φ₂ (y, s)) (F (Φ₂ (y, t))) t)
    {c : ℝ} (hc : c ∈ J₁ ∩ J₂) (hjoin : ∀ y ∈ V, Φ₁ (y, c) = Φ₂ (y, c)) :
    ∃ Φ : E × ℝ → E,
      Qh ℝ ∞ Φ (V ×ˢ (J₁ ∪ J₂)) ∧
      EqOn Φ Φ₁ (V ×ˢ J₁) ∧ EqOn Φ Φ₂ (V ×ˢ J₂) ∧
      ∀ y ∈ V, ∀ t ∈ J₁ ∪ J₂, Φ (y, t) ∈ U ∧
        Qj (fun s => Φ (y, s)) (F (Φ (y, t))) t := by
  classical
  have heq : ∀ y ∈ V, EqOn (fun t => Φ₁ (y, t)) (fun t => Φ₂ (y, t)) (J₁ ∩ J₂) := by
    intro y hy
    exact Poincare.ODE.dsG hU hF (hJ₁.inter hJ₂)
      (hc₁.inter hc₂).isPreconnected (fun t ht => hd₁ y hy t ht.1)
      (fun t ht => hd₂ y hy t ht.2) hc (hjoin y hy)
  let Φ : E × ℝ → E := fun p => if p.2 ∈ J₁ then Φ₁ p else Φ₂ p
  have heq₁ : EqOn Φ Φ₁ (V ×ˢ J₁) := fun p hp => if_pos hp.2
  have heq₂ : EqOn Φ Φ₂ (V ×ˢ J₂) := by
    rintro ⟨y, t⟩ ⟨hy, ht⟩
    by_cases ht₁ : t ∈ J₁
    · exact (if_pos ht₁).trans (heq y hy ⟨ht₁, ht⟩)
    · exact if_neg ht₁
  have aeFm {p : E × ℝ} (hp : p ∈ V ×ˢ J₁) : Φ =ᶠ[𝓝 p] Φ₁ :=
    Filter.Eventually.mono ((hV.prod hJ₁).mem_nhds hp) fun q hq => heq₁ hq
  have aeFn {p : E × ℝ} (hp : p ∈ V ×ˢ J₂) : Φ =ᶠ[𝓝 p] Φ₂ :=
    Filter.Eventually.mono ((hV.prod hJ₂).mem_nhds hp) fun q hq => heq₂ hq
  refine ⟨Φ, ?_, heq₁, heq₂, ?_⟩
  · rintro ⟨y, t⟩ ⟨hy, ht | ht⟩
    · exact ((hs₁.contDiffAt ((hV.prod hJ₁).mem_nhds ⟨hy, ht⟩)).congr_of_eventuallyEq
        (aeFm ⟨hy, ht⟩)).contDiffWithinAt
    · exact ((hs₂.contDiffAt ((hV.prod hJ₂).mem_nhds ⟨hy, ht⟩)).congr_of_eventuallyEq
        (aeFn ⟨hy, ht⟩)).contDiffWithinAt
  · intro y hy t ht
    rcases ht with ht | ht
    · have he : (fun s => Φ (y, s)) =ᶠ[𝓝 t] (fun s => Φ₁ (y, s)) :=
        Filter.Eventually.mono (hJ₁.mem_nhds ht) fun s hs => heq₁ ⟨hy, hs⟩
      rw [heq₁ (show (y, t) ∈ V ×ˢ J₁ from ⟨hy, ht⟩)]
      exact ⟨(hd₁ y hy t ht).1, (hd₁ y hy t ht).2.congr_of_eventuallyEq he⟩
    · have he : (fun s => Φ (y, s)) =ᶠ[𝓝 t] (fun s => Φ₂ (y, s)) :=
        Filter.Eventually.mono (hJ₂.mem_nhds ht) fun s hs => heq₂ ⟨hy, hs⟩
      rw [heq₂ (show (y, t) ∈ V ×ˢ J₂ from ⟨hy, ht⟩)]
      exact ⟨(hd₂ y hy t ht).1, (hd₂ y hy t ht).2.congr_of_eventuallyEq he⟩
variable [FiniteDimensional ℝ E]
theorem aeFo
    {U K : Set E} (hU : IsOpen U) (hK : Qp K) (hKU : K ⊆ U)
    {F : E → E} (hF : Qh ℝ ∞ F U) :
    ∃ δ > 0, ∀ x ∈ K, ∃ (V : Set E) (Φ : E × ℝ → E),
      IsOpen V ∧ x ∈ V ∧ Qh ℝ ∞ Φ (V ×ˢ Ioo (-δ) δ) ∧
      (∀ y ∈ V, Φ (y, 0) = y) ∧
      ∀ y ∈ V, ∀ t ∈ Ioo (-δ) δ, Φ (y, t) ∈ U ∧
        Qj (fun s => Φ (y, s)) (F (Φ (y, t))) t := by
  let P : Set E → Prop := fun S =>
    ∃ δ > 0, ∀ x ∈ S, ∃ (V : Set E) (Φ : E × ℝ → E),
      IsOpen V ∧ x ∈ V ∧ Qh ℝ ∞ Φ (V ×ˢ Ioo (-δ) δ) ∧
      (∀ y ∈ V, Φ (y, 0) = y) ∧
      ∀ y ∈ V, ∀ t ∈ Ioo (-δ) δ, Φ (y, t) ∈ U ∧
        Qj (fun s => Φ (y, s)) (F (Φ (y, t))) t
  change P K
  refine hK.induction_on (p := P) ?_ ?_ ?_ ?_
  · exact ⟨1, zero_lt_one, fun _ hx => False.elim hx⟩
  · rintro S T hST ⟨δ, hδ, h⟩
    exact ⟨δ, hδ, fun x hx => h x (hST hx)⟩
  · rintro S T ⟨δ, hδ, hS⟩ ⟨ε, hε, hT⟩
    have hleft : Ioo (-(min δ ε)) (min δ ε) ⊆ Ioo (-δ) δ :=
      Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
    have hright : Ioo (-(min δ ε)) (min δ ε) ⊆ Ioo (-ε) ε :=
      Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _)
    refine ⟨min δ ε, lt_min hδ hε, ?_⟩
    intro x hx
    rcases hx with hx | hx
    · obtain ⟨V, Φ, hV, hxV, hs, hi, hd⟩ := hS x hx
      exact ⟨V, Φ, hV, hxV, hs.mono (prod_mono_right hleft), hi,
        fun y hy t ht => hd y hy t (hleft ht)⟩
    · obtain ⟨V, Φ, hV, hxV, hs, hi, hd⟩ := hT x hx
      exact ⟨V, Φ, hV, hxV, hs.mono (prod_mono_right hright), hi,
        fun y hy t ht => hd y hy t (hright ht)⟩
  · intro x hx
    obtain ⟨V, δ, Φ, hV, hxV, _, hδ, hs, hi, hm, hd⟩ :=
      dNi hU hF (hKU hx)
    refine ⟨V, mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hxV), δ, hδ, ?_⟩
    intro y hy
    exact ⟨V, Φ, hV, hy, hs, hi, fun z hz t ht => ⟨hm z hz t ht, hd z hz t ht⟩⟩
theorem aex5
    {F : E → E} {U : Set E} (hU : IsOpen U) (hF : Qh ℝ ∞ F U)
    {γ : ℝ → E} {J : Set ℝ} (hJ : IsOpen J) (hcJ : Convex ℝ J)
    (hγ : ∀ t ∈ J, γ t ∈ U ∧ Qj γ (F (γ t)) t)
    {T : ℝ} (hT : 0 ≤ T) (hsub : Icc 0 T ⊆ J) :
    ∃ (V : Set E) (ε : ℝ) (Φ : E × ℝ → E), IsOpen V ∧ γ 0 ∈ V ∧ 0 < ε ∧
      Qh ℝ ∞ Φ (V ×ˢ Ioo (-ε) (T + ε)) ∧
      (∀ y ∈ V, Φ (y, 0) = y) ∧
      ∀ y ∈ V, ∀ t ∈ Ioo (-ε) (T + ε), Φ (y, t) ∈ U ∧
        Qj (fun s => Φ (y, s)) (F (Φ (y, t))) t := by
  have hcompact : Qp (γ '' Icc 0 T) :=
    isCompact_Icc.image_of_continuousOn
      (fun t ht => (hγ t (hsub ht)).2.continuousAt.continuousWithinAt)
  obtain ⟨δ, hδ, hlocal⟩ := aeFo hU hcompact
    (fun _ ⟨t, ht, he⟩ => he ▸ (hγ t (hsub ht)).1) hF
  obtain ⟨N, hN⟩ := exists_nat_gt (T / δ)
  have aF8 : (0 : ℝ) < N := lt_of_le_of_lt (div_nonneg hT hδ.le) hN
  let d : ℝ := T / N
  let s : ℕ → ℝ := fun i => i * d
  have hd : 0 ≤ d := div_nonneg hT aF8.le
  have cQ : d < δ := by
    apply (div_lt_iff₀ aF8).2
    have := (div_lt_iff₀ hδ).mp hN
    nlinarith
  have hs0 : s 0 = 0 := by simp [s]
  have hsN : s N = T := by dsimp [s, d]; field_simp
  have bz1 (i : ℕ) : 0 ≤ s i := mul_nonneg (Nat.cast_nonneg i) hd
  have d3s (i : ℕ) : s (i + 1) = s i + d := by dsimp [s]; push_cast; ring
  have hsle (i : ℕ) (hi : i ≤ N) : s i ≤ T := by
    rw [← hsN]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hd
  have aux : ∀ i, i ≤ N → ∃ (V : Set E) (ε : ℝ) (Φ : E × ℝ → E),
      IsOpen V ∧ γ 0 ∈ V ∧ 0 < ε ∧
      Qh ℝ ∞ Φ (V ×ˢ Ioo (-ε) (s i + ε)) ∧
      (∀ y ∈ V, Φ (y, 0) = y) ∧ Φ (γ 0, s i) = γ (s i) ∧
      ∀ y ∈ V, ∀ t ∈ Ioo (-ε) (s i + ε), Φ (y, t) ∈ U ∧
        Qj (fun r => Φ (y, r)) (F (Φ (y, t))) t := by
    intro i
    induction i with
    | zero =>
      intro _
      obtain ⟨V, Φ, hV, hxV, hs, hi, an1⟩ :=
        hlocal (γ 0) (mem_image_of_mem γ ⟨le_rfl, hT⟩)
      refine ⟨V, δ, Φ, hV, hxV, hδ, ?_, hi, ?_, ?_⟩
      · simpa only [hs0, zero_add] using hs
      · simpa only [hs0] using hi (γ 0) hxV
      · simpa only [hs0, zero_add] using an1
    | succ i ih =>
      intro hi
      obtain ⟨V, ε, Φ, hV, hxV, hε, hsΦ, oC, j6, an1⟩ :=
        ih (Nat.le_of_succ_le hi)
      have hiT : s i ∈ Icc 0 T := ⟨bz1 i, hsle i (Nat.le_of_succ_le hi)⟩
      have hnT : s (i + 1) ∈ Icc 0 T := ⟨bz1 _, hsle _ hi⟩
      obtain ⟨W, Ψ, hW, hxW, hsΨ, shO, fDM⟩ :=
        hlocal (γ (s i)) (mem_image_of_mem γ hiT)
      have bZg : s i ∈ Ioo (-ε) (s i + ε) := ⟨by linarith [bz1 i], by linarith⟩
      let B : E → E := fun y => Φ (y, s i)
      have hsB : Qh ℝ ∞ B V := hsΦ.comp
        (contDiff_id.prodMk contDiff_const).contDiffOn (fun y hy => ⟨hy, bZg⟩)
      let V' : Set E := V ∩ B ⁻¹' W
      have hV' : IsOpen V' := hsB.continuousOn.isOpen_inter_preimage hV hW
      have hxV' : γ 0 ∈ V' := ⟨hxV, by
        change Φ (γ 0, s i) ∈ W
        rwa [j6]⟩
      let J₂ : Set ℝ := Ioo (s i - δ) (s i + δ)
      let Ψ' : E × ℝ → E := fun p => Ψ (B p.1, p.2 - s i)
      have htime (t : ℝ) (ht : t ∈ J₂) : t - s i ∈ Ioo (-δ) δ :=
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hsΨ' : Qh ℝ ∞ Ψ' (V' ×ˢ J₂) := by
        apply hsΨ.comp
        · exact ((hsB.mono inter_subset_left).comp contDiffOn_fst (fun _ hp => hp.1)).prodMk
            (contDiffOn_snd.sub contDiffOn_const)
        · intro p hp
          exact ⟨hp.1.2, htime p.2 hp.2⟩
      have shP : ∀ y ∈ V', ∀ t ∈ J₂, Ψ' (y, t) ∈ U ∧
          Qj (fun r => Ψ' (y, r)) (F (Ψ' (y, t))) t := by
        intro y hy t ht
        refine ⟨(fDM (B y) hy.2 _ (htime t ht)).1, ?_⟩
        simpa [Ψ', Function.comp_def] using
          (fDM (B y) hy.2 _ (htime t ht)).2.scomp t ((hasDerivAt_id t).sub_const (s i))
      have shQ : s i ∈ Ioo (-ε) (s i + ε) ∩ J₂ :=
        ⟨bZg, by constructor <;> linarith⟩
      obtain ⟨Ξ, hsΞ, heqΦ, heqΨ, aeFu⟩ := aeFl hU hF hV'
        isOpen_Ioo isOpen_Ioo (convex_Ioo _ _) (convex_Ioo _ _)
        (hsΦ.mono (prod_mono_left inter_subset_left)) hsΨ'
        (fun y hy => an1 y hy.1) shP shQ (fun y hy => by
          simpa only [Ψ', sub_self, B] using (shO (B y) hy.2).symm)
      let ε' : ℝ := min ε (δ - d) / 2
      have hε' : 0 < ε' := half_pos (lt_min hε (sub_pos.mpr cQ))
      have afJT : ε' ≤ ε :=
        (half_le_self (le_of_lt (lt_min hε (sub_pos.mpr cQ)))).trans (min_le_left _ _)
      have hε'd : d + ε' < δ := by
        have := (half_lt_self (lt_min hε (sub_pos.mpr cQ))).trans_le (min_le_right ε (δ - d))
        dsimp [ε']
        linarith
      have hJsub : Ioo (-ε') (s (i + 1) + ε') ⊆ Ioo (-ε) (s i + ε) ∪ J₂ := by
        intro t ht
        by_cases hto : t < s i + ε
        · exact Or.inl ⟨by linarith [ht.1], hto⟩
        · right
          rw [d3s] at ht
          exact ⟨by linarith, by linarith [ht.2]⟩
      have aeFv : (0 : ℝ) ∈ Ioo (-ε) (s i + ε) :=
        ⟨by linarith, by linarith [bz1 i]⟩
      have kk3 : s (i + 1) ∈ J₂ := by rw [d3s]; constructor <;> linarith
      have aeFw : Ψ' (γ 0, s (i + 1)) = γ (s (i + 1)) := by
        have he : EqOn (fun t => Ψ' (γ 0, t)) γ (J ∩ J₂) :=
          Poincare.ODE.dsG hU hF (hJ.inter isOpen_Ioo)
            (hcJ.inter (convex_Ioo _ _)).isPreconnected
            (fun t ht => shP (γ 0) hxV' t ht.2) (fun t ht => hγ t ht.1)
            ⟨hsub hiT, shQ.2⟩ (by
              simpa only [Ψ', sub_self, B, j6] using shO (γ (s i)) hxW)
        exact he ⟨hsub hnT, kk3⟩
      refine ⟨V', ε', Ξ, hV', hxV', hε', hsΞ.mono (prod_mono_right hJsub), ?_, ?_, ?_⟩
      · intro y hy
        exact (heqΦ (show (y, 0) ∈ V' ×ˢ Ioo (-ε) (s i + ε) from ⟨hy, aeFv⟩)).trans
          (oC y hy.1)
      · exact (heqΨ (show (γ 0, s (i + 1)) ∈ V' ×ˢ J₂ from ⟨hxV', kk3⟩)).trans aeFw
      · exact fun y hy t ht => aeFu y hy t (hJsub ht)
  obtain ⟨V, ε, Φ, hV, hxV, hε, hs, hi, _, hf⟩ := aux N le_rfl
  rw [hsN] at hs hf
  exact ⟨V, ε, Φ, hV, hxV, hε, hs, hi, hf⟩
end Poincare.ODE.aOT
end
end
section
set_option autoImplicit true
noncomputable section
namespace Poincare.ODE.aOT
open Set Filter Metric Bornology
open scoped ContDiff _root_.Topology
private theorem aeFk
    {E : Type*} [Qi E] [Qo ℝ E]
    {V : E → E} (hV : Qx ℝ ∞ V) {γ : ℝ → E}
    (hγ : ∀ t ≥ 0, Qj γ (V (γ t)) t)
    (e : Ja (ℝ × ℝ) E)
    (he : ∀ s t, (s, t) ∈ e.source →
      Qj (fun r => e (s, r)) (V (e (s, t))) t)
    {ε : ℝ} (hε : 0 < ε)
    (agg : Ioo (-ε) ε ×ˢ Ioo (-ε) ε ⊆ e.source)
    {n s u : ℝ} (hn : 2 * ε < n) (hs : s ∈ Ioo (-ε) ε)
    (hu : u ∈ Ioo (-ε) ε) (jcg : γ n = e (s, u)) :
    γ (n - u) = e (s, 0) := by
  let α : ℝ → E := fun t => γ (n + t - u)
  have hα : ∀ t ∈ Ioo (-ε) ε,
      α t ∈ (univ : Set E) ∧ Qj α (V (α t)) t := by
    intro t ht
    refine ⟨mem_univ _, ?_⟩
    have htime : 0 ≤ n + t - u := by linarith [ht.1, hu.2]
    simpa only [α, Function.comp_def, one_smul, id_eq] using
      (hγ (n + t - u) htime).scomp t (((hasDerivAt_id t).const_add n).sub_const u)
  have hη : ∀ t ∈ Ioo (-ε) ε,
      e (s, t) ∈ (univ : Set E) ∧
        Qj (fun r => e (s, r)) (V (e (s, t))) t :=
    fun t ht => ⟨mem_univ _, he s t (agg ⟨hs, ht⟩)⟩
  have oC : α u = e (s, u) := by simpa only [α, add_sub_cancel_right] using jcg
  have heq := Poincare.ODE.dsG isOpen_univ hV.contDiffOn
    isOpen_Ioo (convex_Ioo (-ε) ε).isPreconnected hα hη hu oC
  simpa only [α, add_zero] using heq (show (0 : ℝ) ∈ Ioo (-ε) ε from ⟨by linarith, hε⟩)
theorem aeyo
    {V : Qb ℝ (Fin 2) → Qb ℝ (Fin 2)}
    (hV : Qx ℝ ∞ V) (hne : ∀ p, V p ≠ 0)
    {γ : ℝ → Qb ℝ (Fin 2)}
    (hγ : ∀ t ≥ 0, Qj γ (V (γ t)) t)
    (hbounded : IsBounded (γ '' Ici 0)) :
    ∃ (e : Ja (ℝ × ℝ) (Qb ℝ (Fin 2))) (ε : ℝ),
      0 < ε ∧ Ioo (-ε) ε ×ˢ Ioo (-ε) ε ⊆ e.source ∧
      MapClusterPt (e (0, 0)) atTop γ ∧
      Qh ℝ ∞ e e.source ∧ Qh ℝ ∞ e.symm e.target ∧
      (∀ s t, (s, t) ∈ e.source →
        Qj (fun r => e (s, r)) (V (e (s, t))) t) ∧
      ∀ T : ℝ, ∃ t > T, ∃ s ∈ Ioo (-ε) ε,
        (s, 0) ∈ e.source ∧ γ t = e (s, 0) := by
  have hcompact : Qp (closure (γ '' Ici 0)) := hbounded.isCompact_closure
  have hmem : ∀ᶠ t : ℝ in atTop, γ t ∈ closure (γ '' Ici 0) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact subset_closure (mem_image_of_mem γ ht)
  obtain ⟨p, _, hp⟩ := hcompact.exists_mapClusterPt_of_frequently hmem.frequently
  obtain ⟨e, he0, hep, _, he, hei, an1⟩ :=
    aeEe isOpen_univ hV.contDiffOn (mem_univ p) (hne p)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp e.open_source (0, 0) he0
  have agg : Ioo (-ε) ε ×ˢ Ioo (-ε) ε ⊆ e.source := by
    rintro ⟨s, u⟩ ⟨hs, hu⟩
    apply hball
    rw [mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
      max_lt_iff]
    exact ⟨abs_lt.mpr hs, abs_lt.mpr hu⟩
  let O : Set (Qb ℝ (Fin 2)) :=
    e.target ∩ e.symm ⁻¹' (Ioo (-ε) ε ×ˢ Ioo (-ε) ε)
  have hO : IsOpen O :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target (isOpen_Ioo.prod isOpen_Ioo)
  have hpO : p ∈ O := by
    have hzero : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
    rw [← hep]
    refine ⟨e.map_source he0, ?_⟩
    change e.symm (e (0, 0)) ∈ Ioo (-ε) ε ×ˢ Ioo (-ε) ε
    rw [e.left_inv he0]
    exact ⟨hzero, hzero⟩
  refine ⟨e, ε, hε, agg, hep.symm ▸ hp, he, hei, an1, ?_⟩
  intro T
  have aIB : ∃ᶠ n : ℝ in atTop, γ n ∈ O :=
    (mapClusterPt_iff_frequently.mp hp) O (hO.mem_nhds hpO)
  obtain ⟨n, hnO, hn⟩ :=
    (aIB.and_eventually (eventually_gt_atTop (max T 0 + 3 * ε))).exists
  let s : ℝ := (e.symm (γ n)).1
  let u : ℝ := (e.symm (γ n)).2
  have hs : s ∈ Ioo (-ε) ε := hnO.2.1
  have hu : u ∈ Ioo (-ε) ε := hnO.2.2
  have jcg : γ n = e (s, u) := (e.right_inv hnO.1).symm
  have hnε : 2 * ε < n := by linarith [le_max_right T 0]
  have aqe : γ (n - u) = e (s, 0) :=
    aeFk hV hγ e an1 hε agg hnε hs hu jcg
  refine ⟨n - u, ?_, s, hs, agg ⟨hs, ⟨by linarith, hε⟩⟩, aqe⟩
  linarith [le_max_left T 0, hu.2]
end Poincare.ODE.aOT
end
end
section
set_option autoImplicit true
open Set
open scoped ContDiff
namespace Poincare.ODE
theorem jbJ
    {E : Type*} [Qi E] [Qo ℝ E]
    {F : E → E} (hF : Qx ℝ 1 F) {γ η : ℝ → E} {a b : ℝ}
    (hγ : ∀ t ∈ Icc a b, Qj γ (F (γ t)) t)
    (hη : ∀ t ∈ Icc a b, Qj η (F (η t)) t)
    (heq : γ a = η a) : EqOn γ η (Icc a b) := by
  have hcγ : Qg γ (Icc a b) :=
    fun t ht => (hγ t ht).continuousAt.continuousWithinAt
  have hcη : Qg η (Icc a b) :=
    fun t ht => (hη t ht).continuousAt.continuousWithinAt
  let K := γ '' Icc a b ∪ η '' Icc a b
  have hK : Qp K := (isCompact_Icc.image_of_continuousOn hcγ).union
    (isCompact_Icc.image_of_continuousOn hcη)
  obtain ⟨C, hC⟩ := hF.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => F) (s := fun _ => K)
    (fun _ _ => hC) hcγ
    (fun t ht => (hγ t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => Or.inl ⟨t, Ico_subset_Icc_self ht, rfl⟩) hcη
    (fun t ht => (hη t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => Or.inr ⟨t, Ico_subset_Icc_self ht, rfl⟩) heq
end Poincare.ODE
end
section
set_option autoImplicit true
noncomputable section
open Set MeasureTheory
open scoped ContDiff Topology
namespace Poincare.Analysis.acI.aq7.Canonical
open Interior Sobolev.nz0
theorem ad2K
    {n : ℕ} {U : Set (l9 n)} (hU : IsOpen U)
    {C : Coefficients n} (hC : C.bv3 U)
    (aZT : C.elq U)
    {u : l9 n → ℝ} (hu : Qg u U)
    (hw : cg6 C u U) : Qh ℝ ∞ u U := by
  have hV : IsOpen ((split n) ⁻¹' U) := hU.preimage (split n).continuous
  have huV : Qg (u ∘ split n) ((split n) ⁻¹' U) :=
    hu.comp (split n).continuous.continuousOn (fun _ hx => hx)
  obtain ⟨v, hv, hvu⟩ :=
    Sobolev.g9h.kMf
      (u := u ∘ split n) (Ω := (split n) ⁻¹' U) (by
        intro x hx k
        obtain ⟨r, hr, hrU, nQ⟩ := ad2L
          (m := k) (k := k) hU hC aZT hu hw hx
        refine ⟨(split n) ⁻¹' Metric.ball (split n x) r,
          Metric.isOpen_ball.preimage (split n).continuous,
          Metric.mem_ball_self hr, ?_, ?_⟩
        · intro y hy
          exact hrU (Metric.ball_subset_closedBall hy)
        · exact (nQ.canonical Metric.isOpen_ball).ad2M Metric.isOpen_ball)
  have heq := Measure.eqOn_open_of_ae_eq hvu hV hv.continuousOn huV
  have huc : Qh ℝ ∞ (u ∘ split n) ((split n) ⁻¹' U) :=
    hv.congr (fun x hx => (heq hx).symm)
  have wL := huc.comp (split n).symm.contDiff.contDiffOn
    (show MapsTo (split n).symm U ((split n) ⁻¹' U) from
      fun y hy => by simpa using hy)
  simpa only [Function.comp_def, ContinuousLinearEquiv.apply_symm_apply] using wL
theorem ad2N
    {n : ℕ} {U : Set (l9 n)} (hU : IsOpen U)
    {C : Coefficients n} (hC : C.bv3 U)
    (hpos : ∀ z ∈ U, ∀ ξ : Euclid n, ξ ≠ 0 →
      0 < ∑ i, ∑ j, C.principal i j z * ξ i * ξ j)
    {u : l9 n → ℝ} (hu : Qg u U)
    (hw : cg6 C u U) : Qh ℝ ∞ u U := by
  intro z hz
  obtain ⟨r, hr, hrU, κ, hκ, aZT⟩ :=
    ad2O hU C hC hpos hz
  have hbU : Metric.ball z r ⊆ U := Metric.ball_subset_closedBall.trans hrU
  have hCb : C.bv3 (Metric.ball z r) :=
    ⟨fun i j => (hC.1 i j).mono hbU,
      fun i => (hC.2.1 i).mono hbU, hC.2.2.mono hbU⟩
  have hwb : cg6 C u (Metric.ball z r) :=
    ⟨hw.1.mono_set hbU, fun φ hφ hφc hφb => hw.2 φ hφ hφc (hφb.trans hbU)⟩
  exact ((ad2K Metric.isOpen_ball hCb
    ⟨κ, hκ, fun x hx => aZT x (Metric.ball_subset_closedBall hx)⟩
    (hu.mono hbU) hwb).contDiffAt (Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball_self hr))).contDiffWithinAt
end Poincare.Analysis.acI.aq7.Canonical
end
end
section
noncomputable section
set_option maxSynthPendingDepth 5
set_option backward.isDefEq.respectTransparency false
open PoincareMT Filter
open scoped ContDiff Topology Manifold Bundle InnerProductSpace BigOperators
namespace Poincare.Geometry.avP.aIX
private abbrev E (k : ℕ) := Qb ℝ (Fin k)
private theorem kHa
    {V W : Type*} [Qi V] [InnerProductSpace ℝ V]
    [Qi W] [InnerProductSpace ℝ W]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    (L : V →ₗ[ℝ] W) (hL : ∀ u v, ⟪L u, L v⟫_ℝ = ⟪u, v⟫_ℝ)
    (N : W) (hN : ⟪N, N⟫_ℝ = 1) (hNT : ∀ u, ⟪N, L u⟫_ℝ = 0)
    (hdim : Module.finrank ℝ W = Fintype.card ι + 1) :
    ∃ B : OrthonormalBasis (Option ι) ℝ W,
      B none = N ∧ ∀ i, B (some i) = L (b i) := by
  classical
  let v : Option ι → W := fun i => i.elim N (fun j => L (b j))
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    cases i with
    | none =>
      cases j with
      | none => exact hN
      | some j => exact hNT (b j)
    | some i =>
      cases j with
      | none => exact (real_inner_comm _ _).trans (hNT (b i))
      | some j => simpa only [v, Option.elim_some, hL, Option.some.injEq]
          using b.inner_eq_ite i j
  have hcard : Fintype.card (Option ι) = Module.finrank ℝ W := by
    simpa using hdim.symm
  let a := basisOfOrthonormalOfCardEqFinrank hv hcard
  have ha : Orthonormal ℝ a := by simpa [a] using hv
  refine ⟨a.toOrthonormalBasis ha, ?_, ?_⟩ <;> simp [a, v]
theorem srd {m : ℕ}
    {g : RiemannianMetric (m + 1) (Qb ℝ (Fin (m + 1)))}
    {h : RiemannianMetric m (Qb ℝ (Fin m))}
    (D : aO g) (D' : aO h)
    {F : Qb ℝ (Fin m) → Qb ℝ (Fin (m + 1))}
    {x : Qb ℝ (Fin m)}
    (hF : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ F y)
    (d7 : ∀ᶠ y in 𝓝 x, ∀ a b, h.inner y a b =
      g.inner (F y) (fderiv ℝ F y a) (fderiv ℝ F y b))
    (N : Qb ℝ (Fin (m + 1))) (hN : g.inner (F x) N N = 1)
    (hNT : ∀ a, g.inner (F x) N (fderiv ℝ F x a) = 0) :
    let b := h.orthonormalBasis x
    let A := biu D D' F x N
    D'.aF x = D.aF (F x) - 2 * D.e4 (F x) N N +
      (∑ i, h.inner x (A (b i)) (b i)) ^ 2 -
        ∑ i, ∑ j, (h.inner x (A (b i)) (b j)) ^ 2 := by
  classical
  dsimp only
  let b := h.orthonormalBasis x
  let A := biu D D' F x N
  let L : E m →ₗ[ℝ] E (m + 1) := (fderiv ℝ F x).toLinearMap
  have hL := g7f d7.self_of_nhds
  have hpair (a b c d : E m) :
      g.inner (F x) (ayE D D' F x a b)
        (ayE D D' F x c d) =
      h.inner x (A a) b * h.inner x (A c) d := by
    rw [jfo g (F x) L hL N hN hNT
      _ _ (c7o D D' hF.self_of_nhds d7 c d)]
    rw [g.symm (F x) (ayE D D' F x a b),
      g.symm (F x) (ayE D D' F x c d),
      dw1, dw1]
  have afr (i j) :
      D'.jW x (b i) (b j) (b i) (b j) =
      D.jW (F x) (L (b i)) (L (b j)) (L (b i)) (L (b j)) +
        h.inner x (A (b i)) (b i) * h.inner x (A (b j)) (b j) -
          (h.inner x (A (b i)) (b j)) ^ 2 := by
    rw [g7d D D' hF d7,
      fC1 D D' hF.self_of_nhds (b j) (b i), hpair, hpair]
    simp only [pow_two]
    rfl
  let : Bundle.RiemannianBundle (Qa (𝓡 m) : E m → Type _) :=
    ⟨h.toRiemannianMetric⟩
  let : Bundle.RiemannianBundle (Qa (𝓡 (m + 1)) : E (m + 1) → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨B, hB0, hBi⟩ := kHa b
    (show TangentSpace (𝓡 m) x →ₗ[ℝ] TangentSpace (𝓡 (m + 1)) (F x)
      from L)
    (fun u v => (d7.self_of_nhds u v).symm) N hN hNT (by
      change Module.finrank ℝ (E (m + 1)) =
        Fintype.card (Fin (Module.finrank ℝ (E m))) + 1
      simp [E])
  change ∀ i, B (some i) = L (b i) at hBi
  have hzero : D.jW (F x) N N N N = 0 := by
    have hz := D.awa (F x) N N N N
    linarith
  have asQ : D.e4 (F x) N N =
      ∑ i, D.jW (F x) N (L (b i)) N (L (b i)) := by
    have ht := bRM
      (D.a3N (F x) N N) (g.orthonormalBasis (F x)) B
    simp only [aO.bEt] at ht
    simp_rw [← D.d2K (F x) N] at ht
    simpa only [aO.e4, Fintype.sum_option, hB0, hBi, hzero, zero_add]
      using ht
  have aEL :
      (∑ i, ∑ j, D.jW (F x) (L (b i)) (L (b j)) (L (b i)) (L (b j))) =
        D.aF (F x) - 2 * D.e4 (F x) N N := by
    have hs := D.e8P (F x) B
    simp only [Fintype.sum_option, hB0, hBi, hzero, zero_add,
      Finset.sum_add_distrib] at hs
    simp_rw [← D.d2K (F x) N] at hs
    rw [← asQ] at hs
    linarith
  change (∑ i, ∑ j, D'.jW x (b i) (b j) (b i) (b j)) = _
  simp_rw [afr, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [aEL]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, pow_two, b, A]
end Poincare.Geometry.avP.aIX
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Manifold ContDiff
namespace PoincareMT.aO
variable {n : ℕ} {M N : Type*} [Qc M] [Qc N]
  [T3Space M] [T3Space N]
  [Qm M] [Qq M] [Qm N] [Qq N]
  [Qe (Qb ℝ (Fin n)) M]
  [Qe (Qb ℝ (Fin n)) N]
  [Qf (𝓡 n) ∞ M] [Qf (𝓡 n) ∞ N]
  {g : RiemannianMetric n M} {h : RiemannianMetric n N}
theorem kGm
    (D : aO g) (D' : aO h)
    (e : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N)
    (d7 : ∀ (x : M) (v w : Qa (𝓡 n) x),
      g.inner x v w = h.inner (e x)
        (mfderiv (𝓡 n) (𝓡 n) e x v) (mfderiv (𝓡 n) (𝓡 n) e x w))
    {E : Type*} [Qi E] [Qo ℝ E] (Ψ : ℝ → E) :
    (∫ x, Ψ (D.aF x) ∂g.e6) =
      ∫ y, Ψ (D'.aF y) ∂h.e6 := by
  calc
    _ = ∫ x, Ψ (D'.aF (e x)) ∂g.e6 := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x =>
        congrArg Ψ (D.av9 D' isOpen_univ
          e.contMDiff.contMDiffOn (fun x _ => d7 x) (mem_univ x))
    _ = _ := g.gkz h e.toEquiv
      (g.dLZ h e d7) (fun y => Ψ (D'.aF y))
end PoincareMT.aO
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory TopologicalSpace
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M] [T3Space M]
  [Qm M] [Qq M]
  [Qe (Qb ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem nMK {U : Opens M} (hclosed : IsClosed (U : Set M))
    (g : RiemannianMetric n M) (gU : RiemannianMetric n U)
    (hinner : ∀ (x : U) (v w : Qa (𝓡 n) x),
      gU.inner x v w = g.inner x
        (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → M) x v)
        (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → M) x w)) :
    gU.e6.map Subtype.val = g.e6.restrict U := by
  have hrange : Set.range (Subtype.val : U → M) = (U : Set M) := by
    ext x
    exact ⟨fun ⟨y, hy⟩ => hy ▸ y.property, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  let : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qu (Qb ℝ (Fin n))
      (Qa (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  let mM : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  let : Bundle.RiemannianBundle (Qa (𝓡 n) : U → Type _) :=
    ⟨gU.toRiemannianMetric⟩
  let : Qu (Qb ℝ (Fin n))
      (Qa (𝓡 n) : U → Type _) :=
    ⟨⟨gU.inner, gU.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  let mU : EMetricSpace U := EMetricSpace.ofRiemannianMetric (𝓡 n) U
  have hi : @Isometry U M mU.toPseudoEMetricSpace mM.toPseudoEMetricSpace Subtype.val :=
    fun x y => (dw7 hclosed g gU hinner x y).symm
  have h := @Isometry.map_euclideanHausdorffMeasure U M mU _ _ mM _ _
    Subtype.val n hi
  change gU.e6.map Subtype.val =
    g.e6.restrict (Set.range (Subtype.val : U → M)) at h
  rw [hrange] at h
  exact h
theorem sr3 {U : Opens M} (hclosed : IsClosed (U : Set M))
    (g : RiemannianMetric n M) (gU : RiemannianMetric n U)
    (hinner : ∀ (x : U) (v w : Qa (𝓡 n) x),
      gU.inner x v w = g.inner x
        (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → M) x v)
        (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → M) x w))
    (p : U) (r : ℝ) (h : M → ℝ) :
    (∫ x in gU.ball p r, h x ∂gU.e6) =
      ∫ x in g.ball p r, h x ∂g.e6 := by
  have hpre : (Subtype.val : U → M) ⁻¹' g.ball p r = gU.ball p r := by
    ext x
    simp only [mem_preimage, ball, mem_ofPred_eq,
      dw7 hclosed g gU hinner]
  have hsub : g.ball p r ⊆ (U : Set M) := by
    intro x hx
    exact jew hclosed g p.property
      ((show g.edist p x < ENNReal.ofReal r from hx).trans_le le_top)
  have hi : MeasurableEmbedding (Subtype.val : U → M) :=
    MeasurableEmbedding.subtype_coe U.isOpen.measurableSet
  have he := hi.setIntegral_map (μ := gU.e6) h (g.ball p r)
  rw [nMK hclosed g gU hinner, hpre] at he
  rw [Measure.restrict_restrict_of_subset hsub] at he
  exact he.symm
theorem sr4 {U : Opens M}
    (hclosed : IsClosed (U : Set M))
    (g : RiemannianMetric n M) (gU : RiemannianMetric n U)
    (hinner : ∀ (x : U) (v w : Qa (𝓡 n) x),
      gU.inner x v w = g.inner x
        (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → M) x v)
        (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → M) x w))
    (D : aO g) (DU : aO gU) (p : U) (r : ℝ) :
    (∫ x in gU.ball p r, DU.aF x ∂gU.e6) =
      ∫ x in g.ball p r, D.aF x ∂g.e6 := by
  have hscalar : ∀ x : U, DU.aF x = D.aF x := by
    intro x
    apply DU.av9 D isOpen_univ
      contMDiff_subtype_val.contMDiffOn (fun y _ v w => hinner y v w) (mem_univ x)
  simp_rw [hscalar]
  exact sr3 hclosed g gU hinner p r D.aF
theorem sr5
    (g : RiemannianMetric n M) (D : aO g) (p : M) (r : ℝ) :
    let U := Poincare.atD (Qb ℝ (Fin n)) p
    let gU := g.atF (Subtype.val : U → M)
      (Poincare.auM (𝓡 n) U)
    (∫ x in gU.ball ⟨p, mem_connectedComponent⟩ r,
      gU.abj.aF x ∂gU.e6) =
      ∫ x in g.ball p r, D.aF x ∂g.e6 := by
  dsimp only
  exact sr4 isClosed_connectedComponent g _
    (fun _ _ _ => rfl) D _ ⟨p, mem_connectedComponent⟩ r
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Manifold ContDiff Bundle
universe u v
namespace PoincareMT.RiemannianMetric
section Diffeomorph
variable {n : ℕ} {M : Type u} {N : Type v}
  [Qc M] [Qc N] [T3Space M] [T3Space N]
  [Qm M] [Qq M] [Qm N] [Qq N]
  [Qe (Qb ℝ (Fin n)) M]
  [Qe (Qb ℝ (Fin n)) N]
  [Qf (𝓡 n) ∞ M] [Qf (𝓡 n) ∞ N]
  (gM : RiemannianMetric n M) (gN : RiemannianMetric n N)
  (e : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N)
  (hinner : ∀ (x : M) (v w : Qa (𝓡 n) x),
    gM.inner x v w = gN.inner (e x)
      (mfderiv (𝓡 n) (𝓡 n) e x v) (mfderiv (𝓡 n) (𝓡 n) e x w))
include hinner
theorem nMN :
    MeasurePreserving e gM.e6 gN.e6 := by
  have hm : Measurable (e : M → N) := e.toHomeomorph.measurable
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs]
  have h := jev gM gN e hinner (e ⁻¹' s)
  have he : Function.Surjective (e : M → N) := e.surjective
  rw [Set.image_preimage_eq _ he] at h
  exact h.symm
theorem srR (p : M) (r : ℝ) (h : N → ℝ) :
    (∫ x in gM.ball p r, h (e x) ∂gM.e6) =
      ∫ x in gN.ball (e p) r, h x ∂gN.e6 := by
  have hi := (nMN gM gN e hinner).setIntegral_image_emb
    e.toHomeomorph.measurableEmbedding h (gM.ball p r)
  rw [g6l gM gN e hinner] at hi
  exact hi.symm
theorem srS
    (D : aO gM) (D' : aO gN) (p : M) (r : ℝ) :
    (∫ x in gM.ball p r, D.aF x ∂gM.e6) =
      ∫ x in gN.ball (e p) r, D'.aF x ∂gN.e6 := by
  have hs : ∀ x : M, D.aF x = D'.aF (e x) := by
    intro x
    exact D.av9 D' isOpen_univ
      e.contMDiff.contMDiffOn (fun y _ v w => hinner y v w) (mem_univ x)
  simp_rw [hs]
  exact srR gM gN e hinner p r D'.aF
omit [T3Space M] [T3Space N] [Qm M] [Qq M]
  [Qm N] [Qq N] in
theorem nMO
    (D : aO gM) (D' : aO gN)
    (x : M) (v w : Qa (𝓡 n) x) :
    D.oH x v w = D'.oH (e x)
      (mfderiv (𝓡 n) (𝓡 n) e x v) (mfderiv (𝓡 n) (𝓡 n) e x w) := by
  unfold aO.oH
  rw [D.bdj D' isOpen_univ
    e.contMDiff.contMDiffOn (fun y _ v w => hinner y v w) (mem_univ x)]
  rw [hinner x v v, hinner x w w, hinner x v w]
end Diffeomorph
section Shrink
variable {n : ℕ} {M : Type u} [Qc M] [T3Space M]
  [SecondCountableTopology M] [Qe (Qb ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
local instance aK7 : Small.{0} M :=
  Poincare.Topology.SecondCountable.small M
local instance aK8 :
    Qe (Qb ℝ (Fin n)) (Shrink.{0} M) :=
  Poincare.Manifold.emu _ M
local instance aK9 : Qf (𝓡 n) ∞ (Shrink.{0} M) :=
  Poincare.Manifold.gkr (𝓡 n) M
local instance bsl : T3Space (Shrink.{0} M) :=
  (Poincare.Topology.SecondCountable.bBI M).t3Space
def shrink (g : RiemannianMetric n M) : RiemannianMetric n (Shrink.{0} M) :=
  g.atF (Poincare.Manifold.buK (𝓡 n) M).symm
    (Poincare.Manifold.buK (𝓡 n) M).symm.isLocalDiffeomorph
@[simp] theorem aeWt (g : RiemannianMetric n M)
    (x : Shrink.{0} M) (v w : Qa (𝓡 n) x) :
    g.shrink.inner x v w = g.inner ((equivShrink M).symm x)
      (mfderiv (𝓡 n) (𝓡 n) (Poincare.Manifold.buK (𝓡 n) M).symm x v)
      (mfderiv (𝓡 n) (𝓡 n) (Poincare.Manifold.buK (𝓡 n) M).symm x w) :=
  rfl
theorem srO [PreconnectedSpace M] :
    PreconnectedSpace (Shrink.{0} M) :=
  (Poincare.Topology.SecondCountable.bBI M).surjective.denseRange.preconnectedSpace
    (Poincare.Topology.SecondCountable.bBI M).continuous
@[simp] theorem cj6 (g : RiemannianMetric n M) (x y : Shrink.{0} M) :
    g.shrink.edist x y = g.edist ((equivShrink M).symm x) ((equivShrink M).symm y) :=
  cN0 g.shrink g (Poincare.Manifold.buK (𝓡 n) M).symm
    (fun _ _ _ => rfl) x y
@[simp] theorem e8C (g : RiemannianMetric n M) :
    mC g.shrink ↔ mC g :=
  g6m g.shrink g
    (Poincare.Manifold.buK (𝓡 n) M).symm (fun _ _ _ => rfl)
@[simp] theorem dw6 (g : RiemannianMetric n M)
    (D : aO g) (x : Shrink.{0} M) :
    g.shrink.abj.aF x = D.aF ((equivShrink M).symm x) := by
  exact g.shrink.abj.av9 D isOpen_univ
    (Poincare.Manifold.buK (𝓡 n) M).symm.contMDiff.contMDiffOn
    (fun _ _ _ _ => rfl) (mem_univ x)
theorem srT (g : RiemannianMetric n M)
    (D : aO g) (x : Shrink.{0} M) (v w : Qa (𝓡 n) x) :
    g.shrink.abj.oH x v w =
      D.oH ((equivShrink M).symm x)
        (mfderiv (𝓡 n) (𝓡 n) (Poincare.Manifold.buK (𝓡 n) M).symm x v)
        (mfderiv (𝓡 n) (𝓡 n) (Poincare.Manifold.buK (𝓡 n) M).symm x w) :=
  nMO g.shrink g
    (Poincare.Manifold.buK (𝓡 n) M).symm (fun _ _ _ => rfl)
    g.shrink.abj D x v w
theorem srP (g : RiemannianMetric n M)
    (D : aO g) {κ : ℝ}
    (hsec : ∀ (x : M) (v w : Qa (𝓡 n) x), κ ≤ D.oH x v w) :
    ∀ (x : Shrink.{0} M) (v w : Qa (𝓡 n) x),
      κ ≤ g.shrink.abj.oH x v w := by
  intro x v w
  rw [srT g D]
  exact hsec _ _ _
section Volume
variable [Qm M] [Qq M]
local instance bZx : Qm (Shrink.{0} M) :=
  borel (Shrink.{0} M)
local instance bZy : Qq (Shrink.{0} M) := ⟨rfl⟩
theorem srQ (g : RiemannianMetric n M)
    (D : aO g) (x : Shrink.{0} M) (r : ℝ) :
    (∫ y in g.shrink.ball x r, g.shrink.abj.aF y
      ∂g.shrink.e6) =
      ∫ y in g.ball ((equivShrink M).symm x) r, D.aF y ∂g.e6 :=
  srS g.shrink g
    (Poincare.Manifold.buK (𝓡 n) M).symm (fun _ _ _ => rfl)
    g.shrink.abj D x r
end Volume
end Shrink
end PoincareMT.RiemannianMetric
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open MeasureTheory Set
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT
theorem ouw :
    volume (pJ \ interior pJ) = 0 := by
  let e : aW → (Fin 2 → ℝ) := @WithLp.ofLp 2 (Fin 2 → ℝ)
  let lo : Fin 2 → ℝ := 0
  let hi : Fin 2 → ℝ := ![c9, 1]
  let S : Set aW := e ⁻¹' (Set.pi Set.univ
    (fun i : Fin 2 => Set.Ioo (lo i) (hi i)))
  have hS : IsOpen S := by
    apply (isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)).preimage
    exact PiLp.continuous_ofLp 2 _
  have eMK : S ⊆ pJ := by
    intro p hp
    simp only [S, e, Set.mem_preimage, Set.mem_pi, Set.mem_univ, Set.mem_Ioo] at hp
    change 0 ≤ p 0 ∧ p 0 ≤ c9 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1
    have h0 := hp 0 trivial
    have h1 := hp 1 trivial
    simpa [lo, hi] using ⟨h0.1.le, h0.2.le, h1.1.le, h1.2.le⟩
  have aVG : S ⊆ interior pJ :=
    interior_maximal eMK hS
  have hae : pJ =ᵐ[volume] S := by
    simpa only [S, e, lo, hi] using jum
  apply measure_mono_null _ (ae_eq_set.mp hae).1
  intro p hp
  exact ⟨hp.1, fun aMk => hp.2 (aVG aMk)⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {M : Type u} [Qc M]
  [Qe lQ M] [Qf (𝓡 3) ∞ M]
  {a b : ℝ} {F : bY 3 M (Set.Icc a b)}
theorem ucT
    {circumference : ℝ} (P : oY.ac5 F circumference) (t : ℝ)
    {c0 c1 : ℝ → P.charts.Point}
    (A : agw (P.flow.metric t) c0 c1)
    (ad9 agM : yW (M := M))
    (yI : ∀ eta : ℝ, 0 < eta →
      ∀ D0 : aok (F.metric t) ad9,
        ∃ D1 : aok (F.metric t) agM,
          D1.area ≤ D0.area + fec P t A + eta)
    (ano : ∀ eta : ℝ, 0 < eta →
      ∀ D1 : aok (F.metric t) agM,
        ∃ D0 : aok (F.metric t) ad9,
          D0.area ≤ D1.area + fec P t A + eta) :
    k3e P t A ad9 agM := by
  refine
    { forward := yI
      reverse := ano
      infimum := ?_ }
  intro hD0 hD1
  exact ucQ hD0 hD1 yI ano
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff Bundle intervalIntegral
namespace PoincareMT
theorem ld3 (N : ajz)
    (radius x : ℝ) :
    0 ≤ aot N.metric radius x := by
  exact Real.sqrt_nonneg _
theorem c0d (N : ajz)
    (radius a b : ℝ) (hab : a ≤ b) :
    0 ≤ aki N.metric radius a b := by
  unfold aki
  exact intervalIntegral.integral_nonneg hab
    (fun _ _ => ld3 N radius _)
theorem h9A (N : ajz)
    (radius a b : ℝ) (hab : a ≤ b) :
    0 ≤ aMs N.metric N.connection radius a b := by
  unfold aMs
  apply intervalIntegral.integral_nonneg hab
  intro x _
  exact mul_nonneg (Real.sqrt_nonneg _) (ld3 N radius x)
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Function
open scoped Topology
namespace PoincareMT
theorem uJy
    {alpha : ℝ → d6} {a b : d6}
    (hcont : Qg alpha (Icc 0 1)) (hinj : InjOn alpha (Icc 0 1))
    (rP : (alpha 0 = a ∧ alpha 1 = b) ∨ (alpha 0 = b ∧ alpha 1 = a)) :
    ∃ beta : ℝ → d6,
      Qg beta (Icc 0 1) ∧ InjOn beta (Icc 0 1) ∧
      beta 0 = a ∧ beta 1 = b ∧ beta '' Icc 0 1 = alpha '' Icc 0 1 := by
  rcases rP with hab | hba
  · exact ⟨alpha, hcont, hinj, hab.1, hab.2, rfl⟩
  · let beta : ℝ → d6 := fun t => alpha (1 - t)
    have u7 (t : ℝ) (ht : t ∈ Icc 0 1) : 1 - t ∈ Icc 0 1 :=
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hbc : Qg beta (Icc 0 1) :=
      hcont.comp (continuous_const.sub continuous_id).continuousOn u7
    have hbi : InjOn beta (Icc 0 1) := by
      intro s hs t ht hst
      have heq := hinj (u7 s hs) (u7 t ht) hst
      linarith
    refine ⟨beta, hbc, hbi, ?_, ?_, ?_⟩
    · simpa only [beta, sub_zero] using hba.2
    · simpa only [beta, sub_self] using hba.1
    · change (alpha ∘ fun t => 1 - t) '' Icc (0 : ℝ) 1 = _
      rw [image_comp, image_const_sub_Icc]
      norm_num
private theorem uKi {V : Type*} {G : SimpleGraph V}
    (arc : G.Dart → ℝ → d6) {u v w : V} (h : G.Adj u v)
    (p : G.Walk v w) :
    (⋃ d ∈ (SimpleGraph.Walk.cons h p).darts, arc d '' Icc 0 1) =
      arc ⟨(u, v), h⟩ '' Icc 0 1 ∪ ⋃ d ∈ p.darts, arc d '' Icc 0 1 := by
  ext z
  simp
theorem uKj
    {V : Type*} {G : SimpleGraph V}
    (point : V → d6) (hpoint : Injective point)
    (arc : G.Dart → ℝ → d6)
    (hcont : ∀ d, Qg (arc d) (Icc 0 1))
    (hinj : ∀ d, InjOn (arc d) (Icc 0 1))
    (hstart : ∀ d, arc d 0 = point d.fst)
    (j6 : ∀ d, arc d 1 = point d.snd)
    (nZ : ∀ d e, d.edge ≠ e.edge →
      (arc d '' Icc 0 1 ∩ arc e '' Icc 0 1) ⊆
        {point d.fst, point d.snd} ∩ {point e.fst, point e.snd})
    {u v : V} (p : G.Walk u v) (hp : p.IsPath) (hne : ¬ p.Nil) :
    ∃ gamma : ℝ → d6,
      Qg gamma (Icc 0 1) ∧ InjOn gamma (Icc 0 1) ∧
      gamma 0 = point u ∧ gamma 1 = point v ∧
      gamma '' Icc 0 1 = ⋃ d ∈ p.darts, arc d '' Icc 0 1 := by
  induction p with
  | nil => exact (hne .nil).elim
  | @cons u v w h p ih =>
    have abf : p.IsPath := hp.of_cons
    have hu : u ∉ p.support := (SimpleGraph.Walk.cons_isPath_iff h p |>.mp hp).2
    let d : G.Dart := ⟨(u, v), h⟩
    by_cases hnil : p.Nil
    · cases p with
      | nil =>
        refine ⟨arc d, hcont d, hinj d, hstart d, j6 d, ?_⟩
        simp [d]
      | cons h' p' => exact (SimpleGraph.Walk.not_nil_cons hnil).elim
    · obtain ⟨beta, hbc, hbi, hb0, hb1, daC⟩ := ih abf hnil
      have hjoin : arc d 1 = beta 0 := (j6 d).trans hb0.symm
      have uKk : ∀ s ∈ Icc 0 1, ∀ t ∈ Icc 0 1,
          arc d s = beta t → s = 1 ∧ t = 0 := by
        intro s hs t ht hst
        have bAn : beta t ∈ ⋃ e ∈ p.darts, arc e '' Icc 0 1 :=
          daC ▸ mem_image_of_mem beta ht
        obtain ⟨e, caG⟩ := mem_iUnion.mp bAn
        obtain ⟨he, r, hr, her⟩ := mem_iUnion.mp caG
        have hef : e.fst ∈ p.support := p.dart_fst_mem_support_of_mem_darts he
        have hes : e.snd ∈ p.support := p.dart_snd_mem_support_of_mem_darts he
        have hde : d.edge ≠ e.edge := by
          intro heq
          have heq' : e.edge = s(u, v) := heq.symm
          rcases SimpleGraph.dart_edge_eq_mk'_iff'.mp heq' with hh | hh
          · exact hu (hh.1 ▸ hef)
          · exact hu (hh.2 ▸ hes)
        have rP := nZ d e hde
          ⟨mem_image_of_mem (arc d) hs, ⟨r, hr, her.trans hst.symm⟩⟩
        simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff] at rP
        have hsv : arc d s = point v := by
          rcases rP.1 with hsu | hsv
          · have hpu : arc d s = point u := hsu
            rcases rP.2 with uKl | uKm
            · exact (hu ((hpoint (hpu.symm.trans uKl)).symm ▸ hef)).elim
            · exact (hu ((hpoint (hpu.symm.trans uKm)).symm ▸ hes)).elim
          · exact hsv
        exact ⟨hinj d hs (by norm_num) (hsv.trans (j6 d).symm),
          hbi ht (by norm_num) (hst.symm.trans (hsv.trans hb0.symm))⟩
      obtain ⟨gamma, hgc, hgi, hg0, hg1, ax9⟩ :=
        jw9 (hcont d) hbc (hinj d) hbi hjoin uKk
      refine ⟨gamma, hgc, hgi, hg0.trans (hstart d), hg1.trans hb1, ?_⟩
      rw [ax9, daC, uKi]
theorem uJB
    {V : Type*} {G : SimpleGraph V}
    (point : V → d6) (hpoint : Injective point)
    (arc : G.Dart → ℝ → d6)
    (hcont : ∀ d, Qg (arc d) (Icc 0 1))
    (hinj : ∀ d, InjOn (arc d) (Icc 0 1))
    (hstart : ∀ d, arc d 0 = point d.fst)
    (j6 : ∀ d, arc d 1 = point d.snd)
    (nZ : ∀ d e, d.edge ≠ e.edge →
      (arc d '' Icc 0 1 ∩ arc e '' Icc 0 1) ⊆
        {point d.fst, point d.snd} ∩ {point e.fst, point e.snd})
    {u v : V} (p : G.Walk u v) (hp : p.IsPath) (hne : ¬ p.Nil)
    {base : ℝ → d6}
    (hbase : Qg base (Icc 0 1)) (lfe : InjOn base (Icc 0 1))
    (jxK : base 0 = point u) (dxR : base 1 = point v)
    (le3 : ∀ d ∈ p.darts,
      base '' Icc 0 1 ∩ arc d '' Icc 0 1 ⊆ {point u, point v}) :
    ∃ U W : Set d6,
      IsOpen U ∧ IsOpen W ∧ IsPathConnected U ∧ IsPathConnected W ∧
      Bornology.IsBounded U ∧ ¬ Bornology.IsBounded W ∧ Disjoint U W ∧
      U ∪ W = (base '' Icc 0 1 ∪ (⋃ d ∈ p.darts, arc d '' Icc 0 1))ᶜ ∧
      frontier U = base '' Icc 0 1 ∪ (⋃ d ∈ p.darts, arc d '' Icc 0 1) ∧
      frontier W = base '' Icc 0 1 ∪ (⋃ d ∈ p.darts, arc d '' Icc 0 1) ∧
      Qp (closure U) := by
  obtain ⟨gamma, hgc, hgi, hg0, hg1, ax9⟩ :=
    uKj point hpoint arc hcont hinj hstart j6
      nZ p hp hne
  have uKn : ∀ s ∈ Icc 0 1, ∀ t ∈ Icc 0 1,
      base s = gamma t → (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1) := by
    intro s hs t ht hst
    have bAn : gamma t ∈ ⋃ d ∈ p.darts, arc d '' Icc 0 1 :=
      ax9 ▸ mem_image_of_mem gamma ht
    obtain ⟨d, fLG⟩ := mem_iUnion.mp bAn
    obtain ⟨hd, r, hr, hdr⟩ := mem_iUnion.mp fLG
    have rP := le3 d hd
      ⟨mem_image_of_mem base hs, ⟨r, hr, hdr.trans hst.symm⟩⟩
    simp only [mem_insert_iff, mem_singleton_iff] at rP
    rcases rP with hzero | hone
    · exact Or.inl
        ⟨lfe hs (by norm_num) (hzero.trans jxK.symm),
          hgi ht (by norm_num) (hst.symm.trans (hzero.trans hg0.symm))⟩
    · exact Or.inr
        ⟨lfe hs (by norm_num) (hone.trans dxR.symm),
          hgi ht (by norm_num) (hst.symm.trans (hone.trans hg1.symm))⟩
  simpa only [ax9] using jxa hbase hgc
    lfe hgi (jxK.trans hg0.symm) (dxR.trans hg1.symm) uKn
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology
namespace PoincareMT
theorem uKx
    {gamma : ℝ → d6} {T : ℝ} (hT : 0 < T)
    (kN : Qg gamma (Icc 0 T)) (j6 : gamma 0 = gamma T)
    (hginj : InjOn gamma (Ico 0 T))
    {I : Type*} [Finite I] (f : I → ℝ → d6)
    (hc : ∀ i, Qg (f i) (Icc 0 1))
    (hinj : ∀ i, InjOn (f i) (Icc 0 1))
    (nZ : ∀ i j, i ≠ j → f i '' Icc 0 1 ∩ f j '' Icc 0 1 ⊆ {f i 0, f i 1})
    (hcover : (⋃ i, f i '' Icc 0 1) = gamma '' Icc 0 T)
    {p : d6} (hp : ∃ i, p = f i 0 ∨ p = f i 1) :
    ∃ i j : I, i ≠ j ∧ ∀ k, p ∈ f k '' Icc 0 1 ↔ k = i ∨ k = j := by
  classical
  let S := gamma '' Icc 0 T
  have hsub (i : I) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : f i t ∈ S := by
    change f i t ∈ gamma '' Icc 0 T
    rw [← hcover]
    exact mem_iUnion.mpr ⟨i, t, ht, rfl⟩
  have hpS : p ∈ S := by
    obtain ⟨i, hi⟩ := hp
    rcases hi with rfl | rfl
    · exact hsub i 0 (by simp)
    · exact hsub i 1 (by simp)
  let q : S := ⟨p, hpS⟩
  let g (i : I) (t : ℝ) : S := if ht : t ∈ Icc (0 : ℝ) 1 then
    ⟨f i t, hsub i t ht⟩ else q
  have ag6 (i : I) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (g i t).1 = f i t := by
    simp only [g, dif_pos ht]
  have hgc (i : I) : Qg (g i) (Icc (0 : ℝ) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h : Qt (fun t : Icc (0 : ℝ) 1 =>
        (⟨f i t, hsub i t t.2⟩ : S)) :=
      (hc i).domRestrict.subtype_mk _
    convert h using 1
    funext t
    exact Subtype.ext (ag6 i t t.2)
  have hgi (i : I) : InjOn (g i) (Icc (0 : ℝ) 1) := by
    intro s hs t ht hst
    apply hinj i hs ht
    simpa only [ag6 i s hs, ag6 i t ht] using congrArg Subtype.val hst
  have hmem (i : I) (z : S) :
      z ∈ g i '' Icc (0 : ℝ) 1 ↔ z.1 ∈ f i '' Icc (0 : ℝ) 1 := by
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ht, (ag6 i t ht).symm⟩
    · rintro ⟨t, ht, heq⟩
      exact ⟨t, ht, Subtype.ext ((ag6 i t ht).trans heq)⟩
  have uQD : ∀ i j, i ≠ j →
      g i '' Icc 0 1 ∩ g j '' Icc 0 1 ⊆ {g i 0, g i 1} := by
    intro i j hij z hz
    rcases nZ i j hij ⟨(hmem i z).mp hz.1, (hmem j z).mp hz.2⟩ with hz0 | hz1
    · exact Or.inl (Subtype.ext (hz0.trans (ag6 i 0 (by simp)).symm))
    · exact Or.inr (Subtype.ext (hz1.trans (ag6 i 1 (by simp)).symm))
  have bSN : (⋃ i, g i '' Icc 0 1) = univ := by
    apply eq_univ_of_forall
    intro z
    have hz : z.1 ∈ ⋃ i, f i '' Icc 0 1 := hcover.symm ▸ z.2
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    exact mem_iUnion.mpr ⟨i, (hmem i z).mpr hi⟩
  have hq : ∃ i, q = g i 0 ∨ q = g i 1 := by
    obtain ⟨i, hi⟩ := hp
    refine ⟨i, ?_⟩
    rcases hi with hi | hi
    · exact Or.inl (Subtype.ext (hi.trans (ag6 i 0 (by simp)).symm))
    · exact Or.inr (Subtype.ext (hi.trans (ag6 i 1 (by simp)).symm))
  obtain ⟨i, j, hij, cHN⟩ := uQE
    (uQF hT kN j6 hginj)
    g hgc hgi uQD bSN hq
  exact ⟨i, j, hij, fun k => (hmem k q).symm.trans (cHN k)⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology
namespace PoincareMT
theorem oGF
    (gamma : Bool → ℝ → d6) (sigma : ℝ → d6)
    (T : Bool → ℝ) {S : ℝ} (hg : ∀ e, Qg (gamma e) (Icc 0 (T e)))
    (hs : Qg sigma (Icc 0 S)) (hT : ∀ e, 0 < T e) (hS : 0 < S)
    (hinj : ∀ e, InjOn (gamma e) (Icc 0 (T e))) (hsi : InjOn sigma (Icc 0 S))
    (hstart : sigma 0 = gamma false 0) (j6 : sigma S = gamma true (T true))
    (hjoin : gamma false (T false) = gamma true 0)
    (hab : ∀ x ∈ Icc 0 (T false), ∀ y ∈ Icc 0 (T true),
      gamma false x = gamma true y → x = T false ∧ y = 0)
    (has : ∀ x ∈ Icc 0 (T false), ∀ y ∈ Icc 0 S,
      gamma false x = sigma y → x = 0 ∧ y = 0)
    (hbs : ∀ x ∈ Icc 0 (T true), ∀ y ∈ Icc 0 S,
      gamma true x = sigma y → x = T true ∧ y = S) :
    ∃ loop : ℝ → d6,
      Qg loop (Icc 0 2) ∧ loop 0 = loop 2 ∧ InjOn loop (Ico 0 2) ∧
      loop '' Icc 0 2 = gamma false '' Icc 0 (T false) ∪
        gamma true '' Icc 0 (T true) ∪ sigma '' Icc 0 S := by
  let f (e : Bool) (x : ℝ) := gamma e (T e * x)
  have u7 (e : Bool) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
      T e * x ∈ Icc 0 (T e) :=
    ⟨mul_nonneg (hT e).le hx.1, by nlinarith [hT e, hx.2]⟩
  have hf (e : Bool) : Qg (f e) (Icc 0 1) :=
    (hg e).comp (continuous_const.mul continuous_id).continuousOn (fun _ hx => u7 e hx)
  have hfi (e : Bool) : InjOn (f e) (Icc 0 1) := by
    intro x hx y hy he
    exact mul_left_cancel₀ (hT e).ne' (hinj e (u7 e hx) (u7 e hy) he)
  have uK1 : f false 1 = f true 0 := by
    simpa only [f, mul_one, mul_zero] using hjoin
  have uK2 : ∀ x ∈ Icc 0 1, ∀ y ∈ Icc 0 1,
      f false x = f true y → x = 1 ∧ y = 0 := by
    intro x hx y hy he
    have hh := hab _ (u7 false hx) _ (u7 true hy) he
    constructor
    · nlinarith [hh.1, hT false]
    · exact (mul_eq_zero.mp hh.2).resolve_left (hT true).ne'
  obtain ⟨q, hq, hqi, hq0, hq1, bg8⟩ :=
    jw9 (hf false) (hf true) (hfi false) (hfi true)
      uK1 uK2
  have aNM (e : Bool) : f e '' Icc 0 1 = gamma e '' Icc 0 (T e) := by
    change (gamma e ∘ fun x => T e * x) '' Icc 0 1 = _
    rw [image_comp, image_mul_left_Icc' (hT e)]
    simp only [mul_zero, mul_one]
  rw [aNM false, aNM true] at bg8
  have dmQ : q 0 = gamma false 0 := by simpa only [f, mul_zero] using hq0
  have dQi : q 1 = gamma true (T true) := by simpa only [f, mul_one] using hq1
  have hqs : ∀ x ∈ Icc 0 1, ∀ y ∈ Icc 0 S,
      q x = sigma y → (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = S) := by
    intro x hx y hy he
    have aIa : q x ∈ gamma false '' Icc 0 (T false) ∪
        gamma true '' Icc 0 (T true) := bg8 ▸ mem_image_of_mem q hx
    rcases aIa with ⟨t, ht, htq⟩ | ⟨t, ht, htq⟩
    · obtain ⟨ht0, hy0⟩ := has t ht y hy (htq.trans he)
      refine Or.inl ⟨hqi hx (by norm_num) ?_, hy0⟩
      exact htq.symm.trans ((congrArg (gamma false) ht0).trans dmQ.symm)
    · obtain ⟨htT, hyS⟩ := hbs t ht y hy (htq.trans he)
      refine Or.inr ⟨hqi hx (by norm_num) ?_, hyS⟩
      exact htq.symm.trans ((congrArg (gamma true) htT).trans dQi.symm)
  obtain ⟨loop, hl, he, hi, himage⟩ := jxd
    (by norm_num : (0 : ℝ) < 1) hS hq hs hqi hsi
    (dmQ.trans hstart.symm) (dQi.trans j6.symm) hqs
  exact ⟨loop, hl, he, hi, by rwa [bg8] at himage⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Function
open scoped Topology
namespace PoincareMT
theorem uKJ
    {base alpha beta : ℝ → d6} {a b A u L : ℝ}
    (hab : a < b) (hA : 0 < A) (huL : u < L)
    (hb : Qg base (Icc a b)) (ha : Qt alpha) (hc : Qt beta)
    (hbi : InjOn base (Icc a b)) (hai : InjOn alpha (Icc 0 A))
    (hci : InjOn beta (Icc u L))
    (hstart : base a = alpha 0) (j6 : base b = beta u) (nZ : alpha A = beta L)
    (hba : ∀ x ∈ Icc a b, ∀ t ∈ Icc 0 A, base x = alpha t → x = a ∧ t = 0)
    (hbc : ∀ x ∈ Icc a b, ∀ t ∈ Icc u L, base x = beta t → x = b ∧ t = u)
    (hac : ∀ s ∈ Icc 0 A, ∀ t ∈ Icc u L, alpha s = beta t → s = A ∧ t = L) :
    ∃ U V : Set d6,
      IsOpen U ∧ IsOpen V ∧ IsPathConnected U ∧ IsPathConnected V ∧
      Bornology.IsBounded U ∧ ¬ Bornology.IsBounded V ∧ Disjoint U V ∧
      U ∪ V = (frontier U)ᶜ ∧ frontier V = frontier U ∧
      Qp (closure U) ∧
      frontier U = base '' Icc a b ∪ (alpha '' Icc 0 A ∪ beta '' Icc u L) := by
  let f : ℝ → d6 := fun x => base ((b - a) * x + a)
  let g : ℝ → d6 := fun t => beta (u + t)
  have u7 (x : ℝ) (hx : x ∈ Icc 0 1) : (b - a) * x + a ∈ Icc a b :=
    ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  have b0g (t : ℝ) (ht : t ∈ Icc 0 (L - u)) : u + t ∈ Icc u L :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hf : Qg f (Icc 0 1) := hb.comp
    ((continuous_const.mul continuous_id).add continuous_const).continuousOn u7
  have hg : Qt g := hc.comp (continuous_const.add continuous_id)
  have hfi : InjOn f (Icc 0 1) := by
    intro x hx y hy hxy
    have heq := hbi (u7 x hx) (u7 y hy) hxy
    nlinarith
  have hgi : InjOn g (Icc 0 (L - u)) := by
    intro x hx y hy hxy
    have heq := hci (b0g x hx) (b0g y hy) hxy
    linarith
  have hfa : ∀ x ∈ Icc 0 1, ∀ t ∈ Icc 0 A,
      f x = alpha t → x = 0 ∧ t = 0 := by
    intro x hx t ht hxt
    have hh := hba _ (u7 x hx) t ht hxt
    exact ⟨by nlinarith [hh.1], hh.2⟩
  have hfg : ∀ x ∈ Icc 0 1, ∀ t ∈ Icc 0 (L - u),
      f x = g t → x = 1 ∧ t = 0 := by
    intro x hx t ht hxt
    have hh := hbc _ (u7 x hx) _ (b0g t ht) hxt
    exact ⟨by nlinarith [hh.1], by linarith [hh.2]⟩
  obtain ⟨s, t, hs, hsA, ht, htL, hst, U, V, hU, hV, hpU, hpV,
      hbU, hbV, hd, hcover, hfU, hfV, hcompact⟩ :=
    oFW ha hg hai hgi hf hfi
      (by simpa only [f, mul_zero, zero_add] using hstart)
      (by simpa only [f, g, mul_one, sub_add_cancel, add_zero] using j6)
      hfa hfg ⟨A, ⟨hA.le, le_rfl⟩, L - u, ⟨sub_nonneg.mpr huL.le, le_rfl⟩,
        by simpa only [g, add_sub_cancel] using nZ⟩
  have rP := hac s ⟨hs.le, hsA⟩ (u + t) (b0g t ⟨ht.le, htL⟩) hst
  have hs' : s = A := rP.1
  have ht' : t = L - u := by linarith [rP.2]
  subst s
  subst t
  have aNM : f '' Icc 0 1 = base '' Icc a b := by
    change (base ∘ fun x => (b - a) * x + a) '' Icc 0 1 = _
    rw [image_comp, image_affine_Icc' (sub_pos.mpr hab)]
    simp only [mul_zero, zero_add, mul_one, sub_add_cancel]
  have ax9 : g '' Icc 0 (L - u) = beta '' Icc u L := by
    change (beta ∘ fun t => u + t) '' Icc 0 (L - u) = _
    rw [image_comp, image_const_add_Icc]
    simp only [add_zero, add_sub_cancel]
  rw [aNM, ax9] at hcover hfU hfV
  exact ⟨U, V, hU, hV, hpU, hpV, hbU, hbV, hd,
    by simpa only [hfU] using hcover, hfV.trans hfU.symm, hcompact, hfU⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
namespace PoincareMT
theorem uCq
    (K : ℝ) {delta r : ℝ} (hdelta : 0 < delta)
    (ia6 : delta < 1 / 100) (hr : 0 < r) :
    ∃ q alpha : ℝ, 0 < q ∧ 2 * q ≤ r ∧ q ≤ r ∧
      Real.sqrt (max K 1) * q ≤ 1 / 2 ∧ 0 ≤ alpha ∧
      alpha = 100 * delta / q ∧ 4 * (q / 10) * alpha < 1 ∧
      q / 10 ≤ 3 * q / (1600 * delta) := by
  let kappa : ℝ := Real.sqrt (max K 1)
  have aaS : 0 < kappa :=
    Real.sqrt_pos.mpr (zero_lt_one.trans_le (le_max_right K 1))
  let q : ℝ := min (r / 2) (1 / (2 * kappa))
  have hq : 0 < q := lt_min (by positivity) (by positivity)
  have hqr : q ≤ r / 2 := min_le_left _ _
  have uOQ : q * (2 * kappa) ≤ 1 :=
    (le_div_iff₀ (by positivity : 0 < 2 * kappa)).mp (min_le_right _ _)
  let alpha : ℝ := 100 * delta / q
  have aal : 0 ≤ alpha := by dsimp [alpha]; positivity
  have uOR : alpha * q = 100 * delta :=
    (eq_div_iff hq.ne').mp rfl
  refine ⟨q, alpha, hq, by linarith, by linarith, ?_, aal, rfl, ?_, ?_⟩
  · change kappa * q ≤ 1 / 2
    nlinarith only [uOQ]
  · nlinarith only [uOR, ia6]
  · apply (le_div_iff₀ (by positivity : 0 < 1600 * delta)).mpr
    nlinarith only [mul_lt_mul_of_pos_right ia6 hq, hq]
theorem uCt
    (K : ℝ) {delta q R0 : ℝ} (ia6 : delta < 1 / 100)
    (hq : 0 < q) (hR0 : 0 < R0) :
    ∃ h mu : ℝ, 0 < h ∧ h ≤ q / 100 ∧ h ≤ R0 ∧ 0 < mu ∧
      mu ≤ (1 - delta) ^ 2 * h * (q / 10) ∧
      max K 0 * mu + delta ≤ Real.pi / 2 := by
  let kappa : ℝ := Real.sqrt (max K 1)
  have hmax : 0 < max K 1 := zero_lt_one.trans_le (le_max_right K 1)
  have aaS : 0 < kappa := Real.sqrt_pos.mpr hmax
  have uOS : kappa ^ 2 = max K 1 := Real.sq_sqrt hmax.le
  let h : ℝ := min (q / 100) R0
  have hh : 0 < h := lt_min (by positivity) hR0
  have bov : 0 < 1 - delta := by linarith only [ia6]
  let mu : ℝ := min ((1 - delta) ^ 2 * h * (q / 10)) (1 / (100 * kappa ^ 2))
  have hmu : 0 < mu := lt_min (by positivity) (by positivity)
  have uOT : mu * (100 * kappa ^ 2) ≤ 1 :=
    (le_div_iff₀ (by positivity : 0 < 100 * kappa ^ 2)).mp (min_le_right _ _)
  have acn : max K 0 ≤ kappa ^ 2 := by
    rw [uOS]
    exact max_le (le_max_left K 1) hmax.le
  have aed : max K 0 * mu ≤ 1 / 100 := by
    have acM := mul_le_mul_of_nonneg_right acn hmu.le
    nlinarith only [uOT, acM]
  exact ⟨h, mu, hh, min_le_left _ _, min_le_right _ _, hmu,
    min_le_left _ _, by linarith only [aed, ia6, Real.pi_gt_three]⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {M : Type u} [Qc M] [T2Space M]
  [SecondCountableTopology M]
  [Qe lQ M] [Qf (𝓡 3) ∞ M]
  {a b : ℝ} {F : bY 3 M (Set.Icc a b)}
  {G : bbY F}
theorem ub6
    (dAc : eK7.{u})
    (compact : Qp (Set.univ : Set M))
    (analytic : d44 F G)
    (h5e : ∀ Gamma : Qy abk
        (yW (M := M)), a0w Gamma →
      ∀ zeta : ℝ, 0 < zeta → ∃ N0 : ℕ, 0 < N0 ∧
        ∀ N : ℕ, N0 ≤ N →
          ∃ A : feb (F.metric a) (F.connection a) Gamma zeta,
            A.count = N) :
    jul F G := by
  intro Gamma aag zeta axi
  obtain ⟨N0, hN0, z8⟩ := h5e Gamma aag zeta axi
  refine ⟨N0, hN0, ?_⟩
  intro N hNN
  obtain ⟨raw, hcount⟩ := z8 N hNN
  exact ucd dAc compact analytic aag axi raw hcount
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle intervalIntegral
open MeasureTheory
universe u
namespace PoincareMT
variable {M : Type u} [Qc M]
  [Qe lQ M] [Qf (𝓡 3) ∞ M]
  {a b : ℝ} {F : bY 3 M (Set.Icc a b)}
  {G : bbY F}
  {Gamma : Qy abk (yW (M := M))}
  {zeta : ℝ}
noncomputable def h6z (C : bmm G Gamma zeta)
    (circumference : ℝ) (h : 0 < circumference) (z : abk) (t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..c9,
    abB (G.product circumference h).flow
      ((C.solutions circumference h).curve z) t x *
      oc (G.product circumference h).flow
        ((C.solutions circumference h).curve z) t x
theorem or9 (C : bmm G Gamma zeta)
    (circumference : ℝ) (h : 0 < circumference) (z : abk) (t : ℝ) :
    0 ≤ h6z C circumference h z t := by
  apply intervalIntegral.integral_nonneg (by unfold c9; positivity)
  intro x _
  apply mul_nonneg
  · exact (((G.product circumference h).flow.metric t).toRiemannianMetric.toCore
      ((C.solutions circumference h).curve z x t)).re_inner_nonneg _
  · exact Real.sqrt_nonneg _
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT
variable {M : Type u} [Qc M]
  [Qe lQ M] [Qf (𝓡 3) ∞ M]
  {a b : ℝ} {F : bY 3 M (Icc a b)} {G : bbY F}
  {Gamma : Qy abk (yW (M := M))} {zeta : ℝ}
theorem t97 (C : bmm G Gamma zeta)
    (E : dPD G C) (circumference : ℝ) (h : 0 < circumference)
    (z : abk) {s t ell : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hst : s ≤ t) (hell : ell ≤ aik (G.product circumference h).flow
      ((C.solutions circumference h).curve z) t) :
    ell * Real.exp (-G.K2 * (b - a)) ≤
      aik (G.product circumference h).flow ((C.solutions circumference h).curve z) s := by
  have hnonneg : 0 ≤ aik (G.product circumference h).flow
      ((C.solutions circumference h).curve z) s :=
    intervalIntegral.integral_nonneg_of_forall (by unfold c9; positivity)
      (fun _ => Real.sqrt_nonneg _)
  have hexp : Real.exp (G.K2 * (t - s)) ≤ Real.exp (G.K2 * (b - a)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hs.1, ht.2])
      G.nonnegative.2.2)
  have yI := (E.fIs circumference h z).joK s t hs ht hst
  have abK := mul_le_mul_of_nonneg_right
    (hell.trans (yI.trans (mul_le_mul_of_nonneg_left hexp hnonneg)))
    (Real.exp_nonneg (-G.K2 * (b - a)))
  have hcancel : Real.exp (G.K2 * (b - a)) * Real.exp (-G.K2 * (b - a)) = 1 := by
    rw [← Real.exp_add]
    have hz : G.K2 * (b - a) + -G.K2 * (b - a) = 0 := by ring
    rw [hz, Real.exp_zero]
  simpa only [mul_assoc, hcancel, mul_one] using abK
theorem t98
    (C : bmm G Gamma zeta) (E : dPD G C)
    (circumference : ℝ) (h : 0 < circumference) (z : abk)
    {T ell : ℝ} (hT : T ∈ Icc a b) :
    (∀ t ∈ Icc T b, aik (G.product circumference h).flow
      ((C.solutions circumference h).curve z) t < ell) ∨
    (∀ s ∈ Icc a T, ell * Real.exp (-G.K2 * (b - a)) ≤
      aik (G.product circumference h).flow
        ((C.solutions circumference h).curve z) s) := by
  classical
  by_cases tO : ∀ t ∈ Icc T b, aik (G.product circumference h).flow
      ((C.solutions circumference h).curve z) t < ell
  · exact Or.inl tO
  · push Not at tO
    obtain ⟨t, ht, hell⟩ := tO
    refine Or.inr (fun s hs => t97 C E
      circumference h z ⟨hs.1, hs.2.trans hT.2⟩ ⟨hT.1.trans ht.1, ht.2⟩
        (hs.2.trans ht.1) hell)
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Complex
open scoped Topology ContDiff
namespace PoincareMT.amO
theorem tRt {B : Type*} [NormedRing B]
    [NormedAlgebra ℂ B] [CompleteSpace B] [NormOneClass B]
    {A : ℂ → B} {R B0 : ℝ}
    (hR : 0 < R) (hB : 0 ≤ B0) (hA : AEStronglyMeasurable A volume)
    (hs : Function.support A ⊆ closedBall (0 : ℂ) R)
    (hb : ∀ z, ‖A z‖ ≤ B0) (cQ : 8 * R * B0 < 1 / 2)
    (L : B →L[ℂ] ℂ) :
    ∃ d0 d1 : Lp ℂ 2 (volume : Measure ℂ),
      ∀ φ : ℂ → ℂ, Qx ℝ 1 φ → Qs φ →
        (∫ z, φ z * d0 z) = -∫ z, fderiv ℝ φ z 1 * L (aAT A z) ∧
        (∫ z, φ z * d1 z) = -∫ z, fderiv ℝ φ z I * L (aAT A z) := by
  have hP := d5U hR hB hA hs hb cQ
  have hPb (z : ℂ) : ‖aAT A z‖ ≤ 2 := by
    have hh := norm_le_norm_sub_add (aAT A z) (1 : B)
    rw [norm_one] at hh
    linarith [hP.2.2.1 z]
  let G (z : ℂ) := A z * aAT A z
  have hG : AEStronglyMeasurable G volume := hA.mul hP.1.aestronglyMeasurable
  have hGs : Function.support G ⊆ closedBall (0 : ℂ) R :=
    (Function.support_mul_subset_left _ _).trans hs
  have hGb (z : ℂ) : ‖G z‖ ≤ B0 * 2 :=
    (norm_mul_le _ _).trans (mul_le_mul (hb z) (hPb z) (norm_nonneg _) hB)
  let h (z : ℂ) := L (G z)
  have hh : AEStronglyMeasurable h volume := L.continuous.comp_aestronglyMeasurable hG
  have hhs : Function.support h ⊆ closedBall (0 : ℂ) R :=
    (Function.support_comp_subset (map_zero L) G).trans hGs
  have hhb (z : ℂ) : ‖h z‖ ≤ ‖L‖ * (B0 * 2) :=
    (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hGb z) (norm_nonneg L))
  have olF : MemLp h 2 volume := k2G hh hhs hhb 2
  let u := olF.toLp h
  have heq (z : ℂ) : L (aAT A z) = L 1 + av2 h z := by
    rw [hP.2.1 z, map_add, olG L hG hGs hGb]
  refine ⟨u + bkn u, I • (bkn u - u), ?_⟩
  intro φ hφ hφs
  have hw := k2H hR (by positivity) olF hhs hhb φ hφ hφs
  have hright (v : ℂ) : (∫ z, fderiv ℝ φ z v * L (aAT A z)) =
      ∫ z, fderiv ℝ φ z v * av2 h z := by
    have hc : Qt (fun z => fderiv ℝ φ z v) :=
      (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hcs : Qs (fun z => fderiv ℝ φ z v) := hφs.fderiv_apply ℝ v
    have hz : (∫ z, fderiv ℝ φ z v) = 0 := by
      have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
        (μ := volume) (f := φ) (g := fun _ : ℂ => (1 : ℂ)) (v := v)
        (by simpa only [mul_one] using hc.integrable_of_hasCompactSupport hcs)
        (by simp)
        (by simpa only [mul_one] using hφ.continuous.integrable_of_hasCompactSupport hφs)
        (fun z _ => hφ.differentiable one_ne_zero z) (fun _ _ => differentiableAt_const _)
      simpa only [fderiv_const_apply, zero_apply, mul_zero, integral_zero, mul_one,
        eq_neg_iff_add_eq_zero, zero_add] using h
    have hi0 : Integrable (fun z => fderiv ℝ φ z v * L 1) :=
      (hc.integrable_of_hasCompactSupport hcs).mul_const _
    have hCh : Qt (av2 h) :=
      jr5 (by positivity) hh hhs hhb
    have hi1 : Integrable (fun z => fderiv ℝ φ z v * av2 h z) :=
      (hc.mul hCh).integrable_of_hasCompactSupport hcs.mul_right
    simp_rw [heq, mul_add]
    rw [integral_add hi0 hi1, integral_mul_const, hz, zero_mul, zero_add]
  exact ⟨(hright 1).symm ▸ hw.1, (hright I).symm ▸ hw.2⟩
private theorem olH {F : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hF : Qh ℝ 1 F U) (hFc : Qt F)
    (v : ℂ) (d : Lp ℂ 2 (volume : Measure ℂ))
    (aaj : ∀ φ : ℂ → ℂ, Qx ℝ 1 φ → Qs φ →
      (∫ z, φ z * d z) = -∫ z, fderiv ℝ φ z v * F z) :
    (fun z => fderiv ℝ F z v) =ᵐ[volume.restrict U] d := by
  have hD : Qg (fun z => fderiv ℝ F z v) U :=
    (hF.fderiv_of_isOpen (m := 0) hU (by norm_num)).continuousOn.clm_apply continuousOn_const
  have hd : LocallyIntegrable (fun z => d z) volume := (Lp.memLp d).locallyIntegrable (by norm_num)
  have hzero : ∀ᵐ z ∂volume, z ∈ U → fderiv ℝ F z v - d z = 0 := by
    apply hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hD.locallyIntegrableOn hU.measurableSet |>.sub (hd.locallyIntegrableOn U))
    intro ψ hψ hψs hψU
    let φ : ℂ → ℂ := fun z => (ψ z : ℂ)
    have hφ : ContDiff ℝ 1 φ := Complex.ofRealCLM.contDiff.comp (hψ.of_le (by simp))
    have hφs : Qs φ := hψs.comp_left Complex.ofReal_zero
    have hφU : tsupport φ ⊆ U :=
      (tsupport_comp_subset (map_zero Complex.ofRealCLM) ψ).trans hψU
    have hφD : Qt (fun z => φ z * fderiv ℝ F z v) :=
      (hφ.continuous.continuousOn.mul hD).continuous_of_tsupport_subset hU
        (tsupport_mul_subset_left.trans hφU)
    have hiD : Integrable (fun z => φ z * fderiv ℝ F z v) :=
      hφD.integrable_of_hasCompactSupport hφs.mul_right
    have hiF : Integrable (fun z => φ z * F z) :=
      (hφ.continuous.mul hFc).integrable_of_hasCompactSupport hφs.mul_right
    have hiφ : Qt (fun z => fderiv ℝ φ z v * F z) :=
      ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul hFc
    have tRu : Integrable (fun z => fderiv ℝ φ z v * F z) :=
      hiφ.integrable_of_hasCompactSupport (hφs.fderiv_apply ℝ v).mul_right
    have b96 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable tRu hiD hiF
      (fun z _ => hφ.differentiable one_ne_zero z)
      (fun z hz => (hF.contDiffAt (hU.mem_nhds (hφU hz))).differentiableAt one_ne_zero)
    have hid : Integrable (fun z => φ z * d z) := by
      simpa only [smul_eq_mul] using hd.integrable_smul_left_of_hasCompactSupport
        hφ.continuous hφs
    calc
      _ = ∫ z, φ z * fderiv ℝ F z v - φ z * d z := by
        apply integral_congr_ae
        exact ae_of_all _ fun z => by
          simp only [φ, Complex.real_smul, Pi.sub_apply, mul_sub]
      _ = 0 := by rw [integral_sub hiD hid, b96, aaj φ hφ hφs, sub_self]
  filter_upwards [ae_restrict_of_ae hzero, ae_restrict_mem hU.measurableSet] with z hz hzU
  exact sub_eq_zero.mp (hz hzU)
theorem tRv {n : ℕ} [Nonempty (Fin n)]
    {A : ℂ → (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)} {R B0 : ℝ} {U : Set ℂ}
    (hR : 0 < R) (hB : 0 ≤ B0) (hA : AEStronglyMeasurable A volume)
    (hs : Function.support A ⊆ closedBall (0 : ℂ) R)
    (hb : ∀ z, ‖A z‖ ≤ B0) (cQ : 8 * R * B0 < 1 / 2)
    (hU : IsOpen U) (cfF : Qh ℝ 1 A U)
    (L : ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) →L[ℂ] ℂ) :
    MemLp (fun z => fderiv ℝ (fun w => L (aAT A w)) z 1)
      2 (volume.restrict U) ∧
    MemLp (fun z => fderiv ℝ (fun w => L (aAT A w)) z I)
      2 (volume.restrict U) := by
  have hP := h4g hR hB hA hs hb cQ hU cfF
  have hPc := (d5U hR hB hA hs hb cQ).1
  have hF : Qh ℝ 1 (fun z => L (aAT A z)) U :=
    (L.restrictScalars ℝ).contDiff.comp_contDiffOn hP.1
  have hFc : Qt (fun z => L (aAT A z)) := L.continuous.comp hPc
  obtain ⟨d0, d1, hd⟩ := tRt hR hB hA hs hb cQ L
  have h0 := olH hU hF hFc 1 d0
    (fun φ hφ hφs => (hd φ hφ hφs).1)
  have h1 := olH hU hF hFc I d1
    (fun φ hφ hφs => (hd φ hφ hφs).2)
  exact ⟨((Lp.memLp d0).restrict U).ae_eq h0.symm,
    ((Lp.memLp d1).restrict U).ae_eq h1.symm⟩
end PoincareMT.amO
end
section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter MeasureTheory Complex
open scoped Topology ContDiff Interval
namespace PoincareMT.amO
private theorem jrL {F : ℂ → ℂ} {U : Set ℂ}
    (hc : Qg F U)
    (hd : ∀ z ∈ U, z.im ≠ 0 → Ql ℂ F z)
    {z w : ℂ} (afm : Rectangle z w ⊆ U)
    (kH : (0 ≤ z.im ∧ 0 ≤ w.im) ∨ (z.im ≤ 0 ∧ w.im ≤ 0)) :
    wedgeIntegral z w F = -wedgeIntegral w z F := by
  rw [← add_eq_zero_iff_eq_neg, wedgeIntegral_add_wedgeIntegral_eq]
  apply integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
    F z w (hc.mono afm)
  intro x hx
  have hxu : x ∈ U := afm ⟨Ioo_subset_Icc_self hx.1, Ioo_subset_Icc_self hx.2⟩
  have hxi : x.im ≠ 0 := by
    rcases kH with hpos | hneg
    · have hmin : 0 ≤ min z.im w.im := le_min hpos.1 hpos.2
      exact ne_of_gt (hmin.trans_lt hx.2.1)
    · have hmax : max z.im w.im ≤ 0 := max_le hneg.1 hneg.2
      exact ne_of_lt (hx.2.2.trans_le hmax)
  exact (hd x hxu hxi).differentiableWithinAt
private theorem tQk {F : ℂ → ℂ} {U : Set ℂ}
    (hc : Qg F U)
    (hd : ∀ z ∈ U, z.im ≠ 0 → Ql ℂ F z)
    {z w : ℂ} (afm : Rectangle z w ⊆ U) (hz : z.im ≤ 0) (hw : 0 ≤ w.im) :
    wedgeIntegral z w F = -wedgeIntegral w z F := by
  have hzw : z.im ≤ w.im := hz.trans hw
  have nW : Rectangle z (w.re : ℂ) ⊆ Rectangle z w := by
    rintro x ⟨hx, hy⟩
    have hy' : z.im ≤ x.im ∧ x.im ≤ 0 := by
      simpa only [ofReal_im, uIcc_of_le hz, mem_preimage, mem_Icc] using hy
    exact ⟨by simpa only [ofReal_re] using hx,
      by simpa only [uIcc_of_le hzw, mem_preimage, mem_Icc] using
        And.intro hy'.1 (hy'.2.trans hw)⟩
  have apz : Rectangle (z.re : ℂ) w ⊆ Rectangle z w := by
    rintro x ⟨hx, hy⟩
    have hy' : 0 ≤ x.im ∧ x.im ≤ w.im := by
      simpa only [ofReal_im, uIcc_of_le hw, mem_preimage, mem_Icc] using hy
    exact ⟨by simpa only [ofReal_re] using hx,
      by simpa only [uIcc_of_le hzw, mem_preimage, mem_Icc] using
        And.intro (hz.trans hy'.1) hy'.2⟩
  have hl := jrL hc hd (nW.trans afm)
    (Or.inr ⟨hz, by simp⟩)
  have hu := jrL hc hd (apz.trans afm)
    (Or.inl ⟨by simp, hw⟩)
  have aJ1 (x : ℝ) (hx : x ∈ [[z.re, w.re]]) (a b : ℝ)
      (ha : a ∈ [[z.im, w.im]]) (hb : b ∈ [[z.im, w.im]]) :
      IntervalIntegrable (fun y : ℝ => F (x + y * I)) volume a b := by
    apply ContinuousOn.intervalIntegrable
    apply hc.comp (continuous_const.add (continuous_ofReal.mul continuous_const)).continuousOn
    intro y hy
    apply afm
    have hy' := (uIcc_subset_uIcc ha hb) hy
    simpa [Rectangle, mem_reProdIm] using And.intro hx hy'
  have hzero : (0 : ℝ) ∈ [[z.im, w.im]] := by
    simpa only [uIcc_of_le hzw, mem_Icc] using And.intro hz hw
  have hleft := intervalIntegral.integral_add_adjacent_intervals
    (aJ1 z.re left_mem_uIcc z.im 0 left_mem_uIcc hzero)
    (aJ1 z.re left_mem_uIcc 0 w.im hzero right_mem_uIcc)
  have hright := intervalIntegral.integral_add_adjacent_intervals
    (aJ1 w.re right_mem_uIcc z.im 0 left_mem_uIcc hzero)
    (aJ1 w.re right_mem_uIcc 0 w.im hzero right_mem_uIcc)
  rw [← add_eq_zero_iff_eq_neg, wedgeIntegral_add_wedgeIntegral_eq] at hl hu ⊢
  simp only [ofReal_re, ofReal_im, ofReal_zero, zero_mul, add_zero] at hl hu
  rw [← hleft, ← hright]
  simp only [smul_eq_mul] at hl hu ⊢
  linear_combination hl + hu
theorem tQl {F : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hc : Qg F U)
    (hd : ∀ z ∈ U, z.im ≠ 0 → Ql ℂ F z) :
    DifferentiableOn ℂ F U := by
  apply (isConservativeOn_and_continuousOn_iff_isDifferentiableOn hU).mp
  refine ⟨?_, hc⟩
  have aj4 (z w : ℂ) (hzw : z.im ≤ w.im) (afm : Rectangle z w ⊆ U) :
      wedgeIntegral z w F = -wedgeIntegral w z F := by
    by_cases hz : 0 ≤ z.im
    · exact jrL hc hd afm (Or.inl ⟨hz, hz.trans hzw⟩)
    by_cases hw : w.im ≤ 0
    · exact jrL hc hd afm (Or.inr ⟨hzw.trans hw, hw⟩)
    exact tQk hc hd afm (le_of_not_ge hz) (le_of_not_ge hw)
  intro z w afm
  by_cases hzw : z.im ≤ w.im
  · exact aj4 z w hzw afm
  · have ano : Rectangle w z ⊆ U := by
      simpa only [Rectangle, uIcc_comm] using afm
    have hh := aj4 w z (le_of_not_ge hzw) ano
    simpa only [neg_neg] using (congrArg Neg.neg hh).symm
private theorem tQm {E : Type*}
    [Qi E] [Qo ℂ E] [CompleteSpace E]
    {A Q : ℂ → E →L[ℂ] E} {F : ℂ → E} {z : ℂ}
    (hQ : ContDiffAt ℝ 1 Q z) (hunit : ∀ w, IsUnit (Q w))
    (aoW : ahO Q z = A z * Q z) (hF : ContDiffAt ℝ 1 F z)
    (hFeq : ahO F z = A z (F z)) :
    Ql ℂ (fun w => Ring.inverse (Q w) (F w)) z := by
  let H (w : ℂ) := Ring.inverse (Q w) (F w)
  have aro : (fun w => Q w (H w)) = F := by
    funext w
    change (Q w * Ring.inverse (Q w)) (F w) = F w
    rw [Ring.mul_inverse_cancel _ (hunit w)]
    rfl
  have hInv : ContDiffAt ℝ 1 (fun w => Ring.inverse (Q w)) z := by
    obtain ⟨u, hu⟩ := hunit z
    have hi : ContDiffAt ℝ 1 Ring.inverse (Q z) := by
      simpa only [hu] using contDiffAt_ringInverse ℝ (n := 1) u
    exact hi.comp z hQ
  let L := ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ
  have tQn := (L.contDiff (n := 1)).contDiffAt.comp z hInv
  have hH : Ql ℝ H z :=
    (tQn.clm_apply hF).differentiableAt one_ne_zero
  have hp := h4d (hQ.differentiableAt one_ne_zero) hH
  rw [aro, hFeq, aoW] at hp
  change A z (F z) = A z (Q z (H z)) + Q z (ahO H z) at hp
  rw [congrFun aro z] at hp
  have hzQ : Q z (ahO H z) = 0 := by
    apply add_left_cancel (a := A z (F z))
    simpa only [add_zero] using hp.symm
  have hzero := congrArg (fun v => (Ring.inverse (Q z) : E →L[ℂ] E) v) hzQ
  change (Ring.inverse (Q z) * Q z) (ahO H z) = Ring.inverse (Q z) 0 at hzero
  rw [Ring.inverse_mul_cancel _ (hunit z), map_zero] at hzero
  exact jrM hH hzero
theorem tQo {n : ℕ} [Nonempty (Fin n)]
    {A : ℂ → (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)} {F : ℂ → Fin n → ℂ}
    {R B0 : ℝ} {U : Set ℂ}
    (hR : 0 < R) (hB : 0 ≤ B0) (hA : AEStronglyMeasurable A volume)
    (hs : Function.support A ⊆ closedBall (0 : ℂ) R)
    (hb : ∀ z, ‖A z‖ ≤ B0) (cQ : 8 * R * B0 < 1 / 2)
    (hU : IsOpen U) (cfF : Qh ℝ 1 A (U ∩ {z | z.im ≠ 0}))
    (hF : Qg F U) (gsF : Qh ℝ 1 F (U ∩ {z | z.im ≠ 0}))
    (heq : ∀ z ∈ U, z.im ≠ 0 → ahO F z = A z (F z)) :
    DifferentiableOn ℂ (fun z => Ring.inverse (aAT A z) (F z)) U := by
  let E := Fin n → ℂ
  let P := aAT A
  let H (z : ℂ) := Ring.inverse (P z) (F z)
  have hP := d5U hR hB hA hs hb cQ
  have hV : IsOpen (U ∩ {z : ℂ | z.im ≠ 0}) :=
    hU.inter (isOpen_ne_fun continuous_im continuous_const)
  have ok7 := h4g
    hR hB hA hs hb cQ hV cfF
  have hInv : Qt (fun z => Ring.inverse (P z)) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    obtain ⟨u, hu⟩ := hP.2.2.2 z
    have hi : ContDiffAt ℝ 1 Ring.inverse (P z) := by
      simpa only [hu] using contDiffAt_ringInverse ℝ (n := 1) u
    exact hi.continuousAt.comp (hP.1.continuousAt)
  have hH : Qg H U := by
    have hres := (ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ).continuous.comp hInv
    exact hres.continuousOn.clm_apply hF
  have cZE (z : ℂ) (hz : z ∈ U) (hzi : z.im ≠ 0) : Ql ℂ H z :=
    tQm
      (ok7.1.contDiffAt (hV.mem_nhds ⟨hz, hzi⟩)) hP.2.2.2
      (ok7.2 z ⟨hz, hzi⟩) (gsF.contDiffAt (hV.mem_nhds ⟨hz, hzi⟩)) (heq z hz hzi)
  have jU (i : Fin n) : DifferentiableOn ℂ (fun z => H z i) U := by
    apply tQl hU
      ((continuous_apply i).continuousOn.comp hH (fun _ _ => mem_univ _))
    intro z hz hzi
    exact (ContinuousLinearMap.proj i : E →L[ℂ] ℂ).differentiableAt.comp z (cZE z hz hzi)
  intro z hz
  exact differentiableWithinAt_pi.mpr (fun i => jU i z hz)
theorem tQp {n : ℕ} [Nonempty (Fin n)]
    {A : ℂ → (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)} {F : ℂ → Fin n → ℂ}
    {R B0 : ℝ} {U : Set ℂ}
    (hR : 0 < R) (hB : 0 ≤ B0) (hA : AEStronglyMeasurable A volume)
    (hs : Function.support A ⊆ closedBall (0 : ℂ) R)
    (hb : ∀ z, ‖A z‖ ≤ B0) (cQ : 8 * R * B0 < 1 / 2)
    (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U)
    (cfF : Qh ℝ 1 A (U ∩ {z | z.im ≠ 0}))
    (hF : Qg F U) (gsF : Qh ℝ 1 F (U ∩ {z | z.im ≠ 0}))
    (heq : ∀ z ∈ U, z.im ≠ 0 → ahO F z = A z (F z))
    (hnot : ¬∀ᶠ z in 𝓝 (0 : ℂ), F z = 0) :
    ∃ (m : ℕ) (g : ℂ → Fin n → ℂ), AnalyticAt ℂ g 0 ∧ g 0 ≠ 0 ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), F z = z ^ m • aAT A z (g z) := by
  let H (z : ℂ) := Ring.inverse (aAT A z) (F z)
  have hP := d5U hR hB hA hs hb cQ
  have aro (z : ℂ) : aAT A z (H z) = F z := by
    change (aAT A z * Ring.inverse (aAT A z)) (F z) = F z
    rw [Ring.mul_inverse_cancel _ (hP.2.2.2 z)]
    rfl
  have hH : AnalyticAt ℂ H 0 :=
    (tQo hR hB hA hs hb cQ
      hU cfF hF gsF heq).analyticAt (hU.mem_nhds h0)
  have k2b : ¬∀ᶠ z in 𝓝 (0 : ℂ), H z = 0 := by
    intro hh
    apply hnot
    filter_upwards [hh] with z hz
    rw [← aro z, hz, map_zero]
  obtain ⟨m, g, hg, hg0, xg⟩ := hH.exists_eventuallyEq_pow_smul_nonzero_iff.mpr k2b
  refine ⟨m, g, hg, hg0, ?_⟩
  filter_upwards [xg] with z hz
  rw [← aro z, hz, sub_zero, map_smul]
noncomputable def gsG {E : Type*} [Qi E] [Qo ℂ E]
    (J : E ≃ₗᵢ[ℝ] E) (hJ : ∀ (c : ℂ) v, J (c • v) = star c • J v)
    (A : E →L[ℂ] E) : E →L[ℂ] E where
  toFun v := J (A (J v))
  map_add' v w := by simp only [map_add]
  map_smul' c v := by simp only [hJ, map_smul, star_star, RingHom.id_apply]
  cont := J.continuous.comp (A.continuous.comp J.continuous)
noncomputable def ok8 {E : Type*} [Qi E] [Qo ℂ E]
    (J : E ≃ₗᵢ[ℝ] E) (hJ : ∀ (c : ℂ) v, J (c • v) = star c • J v) :
    (E →L[ℂ] E) →L[ℝ] (E →L[ℂ] E) :=
  LinearMap.mkContinuous
    { toFun := gsG J hJ
      map_add' := by
        intro A B
        ext v
        simp only [gsG, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
          AddHom.coe_mk, add_apply, map_add]
      map_smul' := by
        intro r A
        ext v
        simp only [gsG, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
          AddHom.coe_mk, smul_apply, map_smul, RingHom.id_apply] }
    1 (fun A => by
      rw [one_mul]
      apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A)
      intro v
      change ‖J (A (J v))‖ ≤ ‖A‖ * ‖v‖
      simpa only [J.norm_map] using A.le_opNorm (J v))
theorem tQq {E : Type*} [Qi E] [Qo ℂ E]
    (J : E ≃ₗᵢ[ℝ] E) (hJ : ∀ (c : ℂ) v, J (c • v) = star c • J v)
    {F : ℂ → E} {z : ℂ} (hF : Ql ℝ F (star z)) :
    ahO (fun w => J (F (star w))) z = J (ahO F (star z)) := by
  let L := J.toContinuousLinearEquiv.toContinuousLinearMap
  have hd0 := hF.hasFDerivAt.comp z conjCLE.hasFDerivAt
  have hd := L.hasFDerivAt.comp z hd0
  change HasFDerivAt (fun w => J (F (star w))) _ z at hd
  simp only [ahO, hd.fderiv, bfo, smul_apply, add_apply,
    ContinuousLinearMap.apply_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, conjCLE_apply, map_one, conj_I,
    map_neg, L, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    map_add, hJ]
  simp
noncomputable def dzF {E : Type*} [Qi E] [Qo ℂ E]
    (J : E ≃ₗᵢ[ℝ] E) (F : ℂ → E) (z : ℂ) : E :=
  if 0 ≤ z.im then F z else J (F (star z))
noncomputable def dPf {E : Type*}
    [Qi E] [Qo ℂ E]
    (J : E ≃ₗᵢ[ℝ] E) (hJ : ∀ (c : ℂ) v, J (c • v) = star c • J v)
    (A : ℂ → E →L[ℂ] E) (z : ℂ) : E →L[ℂ] E :=
  if 0 ≤ z.im then A z else gsG J hJ (A (star z))
theorem tQr {E : Type*}
    [Qi E] [Qo ℂ E]
    (J : E ≃ₗᵢ[ℝ] E) {F : ℂ → E} {r : ℝ}
    (hc : Qg F (closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}))
    (hreal : ∀ z ∈ closedBall (0 : ℂ) r, z.im = 0 → J (F z) = F z) :
    Qg (dzF J F) (closedBall (0 : ℂ) r) := by
  classical
  let S : Set ℂ := {z | 0 ≤ z.im}
  have hS : IsClosed S := isClosed_le continuous_const continuous_im
  have nW : closure Sᶜ ⊆ {z : ℂ | z.im ≤ 0} := by
    apply closure_minimal _ (isClosed_le continuous_im continuous_const)
    intro z hz
    change ¬0 ≤ z.im at hz
    exact le_of_not_ge hz
  have j4 : Qg F (closedBall (0 : ℂ) r ∩ closure S) := by
    simpa only [hS.closure_eq] using hc
  have acR : Qg (fun z => J (F (star z)))
      (closedBall (0 : ℂ) r ∩ closure Sᶜ) := by
    apply J.continuous.comp_continuousOn
    apply hc.comp continuous_star.continuousOn
    intro z hz
    refine ⟨?_, ?_⟩
    · simpa only [mem_closedBall_zero_iff, norm_star] using hz.1
    · have hi : z.im ≤ 0 := nW hz.2
      change 0 ≤ (star z).im
      simpa only [star_def, conj_im, neg_nonneg] using hi
  have fq (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) r ∩ frontier S) :
      F z = J (F (star z)) := by
    have hnonneg : 0 ≤ z.im := hS.frontier_subset hz.2
    have atw : z.im ≤ 0 := nW (by
      rw [frontier_eq_closure_inter_closure] at hz
      exact hz.2.2)
    have him : z.im = 0 := le_antisymm atw hnonneg
    have ab8 : star z = z := by
      apply Complex.ext
      · simp
      · simp [him]
    rw [ab8]
    exact (hreal z hz.1 him).symm
  exact j4.piecewise fq acR
private theorem ok9 {E : Type*}
    [Qi E] [Qo ℝ E]
    {F G : ℂ → E} {U : Set ℂ} (hU : IsOpen U)
    (hF : Qh ℝ 1 F (U ∩ {z | 0 < z.im}))
    (hG : Qh ℝ 1 G (U ∩ {z | z.im < 0})) :
    Qh ℝ 1 (fun z => if 0 ≤ z.im then F z else G z)
      (U ∩ {z | z.im ≠ 0}) := by
  intro z hz
  rcases lt_or_gt_of_ne hz.2 with hneg | hpos
  · have hlocal : (fun w => if 0 ≤ w.im then F w else G w) =ᶠ[𝓝 z] G := by
      filter_upwards [continuous_im.continuousAt.eventually (gt_mem_nhds hneg)] with w hw
      exact if_neg (not_le.mpr hw)
    exact ((hG.contDiffAt ((hU.inter (isOpen_lt continuous_im continuous_const)).mem_nhds
      ⟨hz.1, hneg⟩)).congr_of_eventuallyEq hlocal).contDiffWithinAt
  · have hlocal : (fun w => if 0 ≤ w.im then F w else G w) =ᶠ[𝓝 z] F := by
      filter_upwards [continuous_im.continuousAt.eventually (lt_mem_nhds hpos)] with w hw
      exact if_pos hw.le
    exact ((hF.contDiffAt ((hU.inter (isOpen_lt continuous_const continuous_im)).mem_nhds
      ⟨hz.1, hpos⟩)).congr_of_eventuallyEq hlocal).contDiffWithinAt
theorem tQs {E : Type*}
    [Qi E] [Qo ℂ E]
    (J : E ≃ₗᵢ[ℝ] E) {F : ℂ → E} {r : ℝ}
    (hF : Qh ℝ 1 F (ball (0 : ℂ) r ∩ {z | 0 < z.im})) :
    Qh ℝ 1 (dzF J F) (ball (0 : ℂ) r ∩ {z | z.im ≠ 0}) := by
  apply ok9 isOpen_ball hF
  apply J.toContinuousLinearEquiv.contDiff.comp_contDiffOn
  apply hF.comp conjCLE.contDiff.contDiffOn
  intro z hz
  refine ⟨?_, ?_⟩
  · simpa only [mem_ball_zero_iff, conjCLE_apply, norm_conj] using hz.1
  · simpa only [mem_ofPred_eq, conjCLE_apply, conj_im, neg_pos] using hz.2
theorem tQt {E : Type*}
    [Qi E] [Qo ℂ E]
    (J : E ≃ₗᵢ[ℝ] E) (hJ : ∀ (c : ℂ) v, J (c • v) = star c • J v)
    {A : ℂ → E →L[ℂ] E} {r : ℝ}
    (hA : Qh ℝ 1 A (ball (0 : ℂ) r ∩ {z | 0 < z.im})) :
    Qh ℝ 1 (dPf J hJ A)
      (ball (0 : ℂ) r ∩ {z | z.im ≠ 0}) := by
  apply ok9 isOpen_ball hA
  apply (ok8 J hJ).contDiff.comp_contDiffOn
  apply hA.comp conjCLE.contDiff.contDiffOn
  intro z hz
  refine ⟨?_, ?_⟩
  · simpa only [mem_ball_zero_iff, conjCLE_apply, norm_conj] using hz.1
  · simpa only [mem_ofPred_eq, conjCLE_apply, conj_im, neg_pos] using hz.2
theorem tQu {E : Type*}
    [Qi E] [Qo ℂ E]
    (J : E ≃ₗᵢ[ℝ] E) (hJ : ∀ (c : ℂ) v, J (c • v) = star c • J v)
    (hJJ : Function.Involutive J) {F : ℂ → E} {A : ℂ → E →L[ℂ] E} {r : ℝ}
    (hF : Qh ℝ 1 F (ball (0 : ℂ) r ∩ {z | 0 < z.im}))
    (heq : ∀ z ∈ ball (0 : ℂ) r, 0 < z.im → ahO F z = A z (F z))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) r) (hzi : z.im ≠ 0) :
    ahO (dzF J F) z =
      dPf J hJ A z (dzF J F z) := by
  rcases lt_or_gt_of_ne hzi with hneg | hpos
  · have hlocal : dzF J F =ᶠ[𝓝 z] fun w => J (F (star w)) := by
      filter_upwards [continuous_im.continuousAt.eventually (gt_mem_nhds hneg)] with w hw
      exact if_neg (not_le.mpr hw)
    have hconj : star z ∈ ball (0 : ℂ) r := by
      simpa only [mem_ball_zero_iff, norm_star] using hz
    have ola : 0 < (star z).im := by simpa only [star_def, conj_im, neg_pos] using hneg
    have hreg := hF.contDiffAt ((isOpen_ball.inter
      (isOpen_lt continuous_const continuous_im)).mem_nhds ⟨hconj, ola⟩)
    have hdiff := hreg.differentiableAt one_ne_zero
    have hbar : ahO (dzF J F) z = ahO (fun w => J (F (star w))) z :=
      congrArg bfo hlocal.fderiv_eq
    rw [hbar, tQq J hJ hdiff, heq (star z) hconj ola]
    simp only [dPf, dzF, if_neg (not_le.mpr hneg),
      gsG, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk]
    rw [hJJ (F (star z))]
  · have hlocal : dzF J F =ᶠ[𝓝 z] F := by
      filter_upwards [continuous_im.continuousAt.eventually (lt_mem_nhds hpos)] with w hw
      exact if_pos hw.le
    have hbar : ahO (dzF J F) z = ahO F z :=
      congrArg bfo hlocal.fderiv_eq
    rw [hbar, heq z hz hpos]
    simp only [dPf, dzF, if_pos hpos.le]
theorem tQv {E : Type*}
    [Qi E] [Qo ℂ E]
    (J : E ≃ₗᵢ[ℝ] E) (hJ : ∀ (c : ℂ) v, J (c • v) = star c • J v)
    {A : ℂ → E →L[ℂ] E} {r : ℝ} (hr : 0 < r)
    (hc : Qg A (closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}))
    (cfF : Qh ℝ 1 A (ball (0 : ℂ) r ∩ {z | 0 < z.im})) :
    ∃ (A0 : ℂ → E →L[ℂ] E) (R B0 : ℝ),
      0 < R ∧ R < r ∧ 0 ≤ B0 ∧ AEStronglyMeasurable A0 volume ∧
      Function.support A0 ⊆ closedBall (0 : ℂ) R ∧
      (∀ z, ‖A0 z‖ ≤ B0) ∧ 8 * R * B0 < 1 / 2 ∧
      Qh ℝ 1 A0 (ball (0 : ℂ) R ∩ {z | z.im ≠ 0}) ∧
      ∀ z ∈ ball (0 : ℂ) R, A0 z = dPf J hJ A z := by
  classical
  have j4 : IsClosed {z : ℂ | 0 ≤ z.im} :=
    isClosed_le continuous_const continuous_im
  have hK := (isCompact_closedBall (0 : ℂ) r).inter_right j4
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc
  let B0 := max C 0
  have hB : 0 ≤ B0 := le_max_right _ _
  have hbound (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}) :
      ‖A z‖ ≤ B0 := (hC z hz).trans (le_max_left _ _)
  obtain ⟨rho, jD, k2c⟩ := exists_pos_mul_lt
    (by norm_num : (0 : ℝ) < 1 / 2) (8 * B0)
  obtain ⟨R, hR, dl9⟩ := exists_between (lt_min hr jD)
  have hRr : R < r := dl9.trans_le (min_le_left _ _)
  have bz9 : R < rho := dl9.trans_le (min_le_right _ _)
  have cQ : 8 * R * B0 < 1 / 2 := by
    calc
      _ = (8 * B0) * R := by ring
      _ ≤ (8 * B0) * rho := mul_le_mul_of_nonneg_left bz9.le (by positivity)
      _ < _ := k2c
  let K := closedBall (0 : ℂ) R ∩ {z | 0 ≤ z.im}
  have hKm : MeasurableSet K := isClosed_closedBall.measurableSet.inter j4.measurableSet
  have hKsub : K ⊆ closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im} :=
    fun _ hz => ⟨closedBall_subset_closedBall hRr.le hz.1, hz.2⟩
  let D := K.indicator A
  have hDm : AEStronglyMeasurable D volume :=
    (aestronglyMeasurable_indicator_iff hKm).mpr ((hc.mono hKsub).aestronglyMeasurable hKm)
  have hDb (z : ℂ) : ‖D z‖ ≤ B0 := by
    by_cases hz : z ∈ K
    · simpa only [D, indicator_of_mem hz] using hbound z (hKsub hz)
    · simpa only [D, indicator_of_notMem hz, norm_zero] using hB
  have b90 (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) R) (hi : 0 ≤ z.im) :
      D z = A z := indicator_of_mem (show z ∈ K from ⟨hz, hi⟩) A
  let A0 := dPf J hJ D
  have ep3 : AEStronglyMeasurable A0 volume := by
    have tQw := hDm.comp_quasiMeasurePreserving conjLIE.measurePreserving.quasiMeasurePreserving
    have bmt := (ok8 J hJ).continuous.comp_aestronglyMeasurable tQw
    exact AEStronglyMeasurable.piecewise j4.measurableSet hDm.restrict bmt.restrict
  have hnorm (T : E →L[ℂ] E) : ‖gsG J hJ T‖ ≤ ‖T‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T)
    intro v
    change ‖J (T (J v))‖ ≤ ‖T‖ * ‖v‖
    simpa only [J.norm_map] using T.le_opNorm (J v)
  have h4h (z : ℂ) : ‖A0 z‖ ≤ B0 := by
    dsimp only [A0, dPf]
    split_ifs
    · exact hDb z
    · exact (hnorm _).trans (hDb (star z))
  have cyE : Function.support A0 ⊆ closedBall (0 : ℂ) R := by
    intro z hz
    by_contra hnot
    have hDz : D z = 0 := indicator_of_notMem (fun h => hnot h.1) A
    have hDs : D (star z) = 0 := by
      apply indicator_of_notMem
      intro h
      apply hnot
      simpa only [mem_closedBall_zero_iff, norm_star] using h.1
    have hzero : A0 z = 0 := by
      dsimp only [A0, dPf]
      split_ifs
      · exact hDz
      · rw [hDs]
        apply ContinuousLinearMap.ext
        intro v
        change J ((0 : E →L[ℂ] E) (J v)) = 0
        simp
    exact hz hzero
  have heq (z : ℂ) (hz : z ∈ ball (0 : ℂ) R) :
      A0 z = dPf J hJ A z := by
    by_cases hi : 0 ≤ z.im
    · dsimp only [A0, dPf]
      rw [if_pos hi, if_pos hi, b90 z (ball_subset_closedBall hz) hi]
    · have dzG : star z ∈ closedBall (0 : ℂ) R := by
        simpa only [mem_closedBall_zero_iff, norm_star] using ball_subset_closedBall hz
      have hsi : 0 ≤ (star z).im := by
        simpa only [star_def, conj_im, neg_nonneg] using le_of_not_ge hi
      dsimp only [A0, dPf]
      rw [if_neg hi, if_neg hi, b90 (star z) dzG hsi]
  have jrN : Qh ℝ 1 A0 (ball (0 : ℂ) R ∩ {z | z.im ≠ 0}) := by
    have hAr : Qh ℝ 1 A (ball (0 : ℂ) R ∩ {z | 0 < z.im}) :=
      cfF.mono (fun _ hz => ⟨ball_subset_ball hRr.le hz.1, hz.2⟩)
    exact (tQt J hJ hAr).congr (fun z hz => heq z hz.1)
  exact ⟨A0, R, B0, hR, hRr, hB, ep3, cyE, h4h, cQ, jrN, heq⟩
theorem olb {n : ℕ} [Nonempty (Fin n)]
    (J : (Fin n → ℂ) ≃ₗᵢ[ℝ] (Fin n → ℂ))
    (hJ : ∀ (c : ℂ) v, J (c • v) = star c • J v)
    (hJJ : Function.Involutive J)
    {F : ℂ → Fin n → ℂ} {A : ℂ → (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)} {r : ℝ}
    (hr : 0 < r)
    (hF : Qg F (closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}))
    (gsF : Qh ℝ 1 F (ball (0 : ℂ) r ∩ {z | 0 < z.im}))
    (hA : Qg A (closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}))
    (cfF : Qh ℝ 1 A (ball (0 : ℂ) r ∩ {z | 0 < z.im}))
    (heq : ∀ z ∈ ball (0 : ℂ) r, 0 < z.im → ahO F z = A z (F z))
    (hreal : ∀ z ∈ closedBall (0 : ℂ) r, z.im = 0 → J (F z) = F z) :
    ∃ (A0 : ℂ → (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) (R B0 : ℝ),
      0 < R ∧ R < r ∧ 0 ≤ B0 ∧ AEStronglyMeasurable A0 volume ∧
      Function.support A0 ⊆ closedBall (0 : ℂ) R ∧
      (∀ z, ‖A0 z‖ ≤ B0) ∧ 8 * R * B0 < 1 / 2 ∧
      Qh ℝ 1 A0 (ball (0 : ℂ) R ∩ {z | z.im ≠ 0}) ∧
      (∀ z ∈ ball (0 : ℂ) R, A0 z = dPf J hJ A z) ∧
      ((∀ᶠ z in 𝓝[{z : ℂ | 0 ≤ z.im}] 0, F z = 0) ∨
        ∃ (m : ℕ) (g : ℂ → Fin n → ℂ), AnalyticAt ℂ g 0 ∧ g 0 ≠ 0 ∧
          aAT A0 0 (g 0) ≠ 0 ∧
          ContinuousAt (fun z => aAT A0 z (g z)) 0 ∧
          ∀ᶠ z in 𝓝[{z : ℂ | 0 ≤ z.im}] 0,
            F z = z ^ m • aAT A0 z (g z)) := by
  classical
  obtain ⟨A0, R, B0, hR, hRr, hB, ep3, cyE, h4h, cQ, jrN, olc⟩ :=
    tQv J hJ hr hA cfF
  refine ⟨A0, R, B0, hR, hRr, hB, ep3, cyE, h4h, cQ, jrN, olc, ?_⟩
  let F0 := dzF J F
  have hF0 : Qg F0 (ball (0 : ℂ) R) :=
    (tQr J hF hreal).mono
      (fun _ hz => closedBall_subset_closedBall hRr.le (ball_subset_closedBall hz))
  have tQx : Qh ℝ 1 F0 (ball (0 : ℂ) R ∩ {z | z.im ≠ 0}) :=
    (tQs J gsF).mono
      (fun _ hz => ⟨ball_subset_ball hRr.le hz.1, hz.2⟩)
  have tQy (z : ℂ) (hz : z ∈ ball (0 : ℂ) R) (hi : z.im ≠ 0) :
      ahO F0 z = A0 z (F0 z) := by
    rw [olc z hz]
    exact tQu J hJ hJJ gsF heq (ball_subset_ball hRr.le hz) hi
  by_cases hzero : ∀ᶠ z in 𝓝 (0 : ℂ), F0 z = 0
  · left
    filter_upwards [hzero.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hi
    simpa only [F0, dzF, if_pos hi] using hz
  · right
    obtain ⟨m, g, hg, hg0, xg⟩ := tQp
      hR hB ep3 cyE h4h cQ isOpen_ball (mem_ball_self hR)
      jrN hF0 tQx tQy hzero
    have hP := d5U hR hB ep3 cyE h4h cQ
    have tQz : aAT A0 0 (g 0) ≠ 0 := by
      intro hzero
      apply hg0
      have h := congrArg
        (fun v => (Ring.inverse (aAT A0 0) :
          (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) v) hzero
      change (Ring.inverse (aAT A0 0) * aAT A0 0) (g 0) = _ at h
      rw [Ring.inverse_mul_cancel _ (hP.2.2.2 0)] at h
      simpa using h
    have hcont : ContinuousAt (fun z => aAT A0 z (g z)) 0 :=
      hP.1.continuousAt.clm_apply hg.continuousAt
    refine ⟨m, g, hg, hg0, tQz, hcont, ?_⟩
    filter_upwards [xg.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hi
    simpa only [F0, dzF, if_pos hi] using hz
end PoincareMT.amO
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Complex
open scoped Topology ContDiff
namespace PoincareMT.atB
open amO
variable {E : Type*} [Qi E] [Qo ℂ E]
theorem ok4 {F : ℂ → E} {psi : ℂ → ℂ} {z p : ℂ}
    (hF : Ql ℝ F (psi z)) (aad : Qj psi p z) :
    ahO (F ∘ psi) z = star p • ahO F (psi z) := by
  have hd := hF.hasFDerivAt.comp z (aad.hasFDerivAt.restrictScalars ℝ)
  have hcol (v : ℂ) : fderiv ℝ (F ∘ psi) z v = fderiv ℝ F (psi z) (v * p) := by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] using
      congrArg (fun D : ℂ →L[ℝ] E => D v) hd.fderiv
  change (2 : ℂ)⁻¹ • (fderiv ℝ (F ∘ psi) z 1 +
    I • fderiv ℝ (F ∘ psi) z I) = star p •
      ((2 : ℂ)⁻¹ • (fderiv ℝ F (psi z) 1 + I • fderiv ℝ F (psi z) I))
  rw [hcol, hcol, one_mul]
  have ab8 : star p = (p.re : ℂ) - (p.im : ℂ) * I := by
    apply Complex.ext <;> simp
  have hlin : fderiv ℝ F (psi z) p + I • fderiv ℝ F (psi z) (I * p) =
      star p • (fderiv ℝ F (psi z) 1 + I • fderiv ℝ F (psi z) I) := by
    rw [ab8, fdA _ p, fdA _ (I * p)]
    simp only [I_mul_re, I_mul_im, ofReal_neg, smul_add, smul_smul,
      sub_mul, mul_assoc, I_mul_I, mul_neg_one, sub_neg_eq_add]
    module
  rw [hlin, smul_comm]
theorem k18 {n : ℕ}
    {G : ℂ → Qb ℝ (Fin n)} {psi : ℂ → ℂ} {z p : ℂ}
    (hG : Ql ℝ G (psi z)) (aad : Qj psi p z) :
    amD (G ∘ psi) z = p • amD G (psi z) := by
  have hd := hG.hasFDerivAt.comp z (aad.hasFDerivAt.restrictScalars ℝ)
  have hcol (v : ℂ) : fderiv ℝ (G ∘ psi) z v = fderiv ℝ G (psi z) (v * p) := by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] using
      congrArg (fun D : ℂ →L[ℝ] Qb ℝ (Fin n) => D v) hd.fderiv
  let L := aTt.comp (fderiv ℝ G (psi z))
  have hlin : L p - I • L (I * p) = p • (L 1 - I • L I) := by
    rw [fdA L p, fdA L (I * p)]
    conv_rhs => rw [← Complex.re_add_im p]
    simp only [I_mul_re, I_mul_im, ofReal_neg, smul_sub, smul_add, smul_smul,
      add_mul, mul_assoc, I_mul_I, mul_neg_one]
    module
  simpa only [amD, hcol, one_mul, L, ContinuousLinearMap.comp_apply] using hlin
theorem ok5 {p : ℂ → ℂ} {F : ℂ → E} {z : ℂ}
    (hp : Ql ℝ p z) (hF : Ql ℝ F z) :
    ahO (fun w => p w • F w) z = ahO p z • F z + p z • ahO F z := by
  have hd := hp.hasFDerivAt.smul hF.hasFDerivAt
  have hcol (v : ℂ) : fderiv ℝ (fun w => p w • F w) z v =
      p z • fderiv ℝ F z v + fderiv ℝ p z v • F z := by
    exact congrArg (fun D : ℂ →L[ℝ] E => D v) hd.fderiv
  simp only [ahO, bfo, smul_apply, add_apply, ContinuousLinearMap.apply_apply,
    hcol, smul_add, smul_smul, add_smul]
  module
theorem tQg
    {F : ℂ → E} {A : ℂ → E →L[ℂ] E} {psi p : ℂ → ℂ} {z : ℂ}
    (hF : Ql ℝ F (psi z)) (aad : Qj psi (p z) z)
    (hp : Ql ℂ p z) (heq : ahO F (psi z) = A (psi z) (F (psi z))) :
    ahO (fun w => p w • F (psi w)) z =
      (star (p z) • A (psi z)) (p z • F (psi z)) := by
  have hs : ahO (fun w => p w • F (psi w)) z =
      ahO p z • F (psi z) + p z • ahO (F ∘ psi) z := by
    convert! ok5 (hp.restrictScalars ℝ)
      (hF.comp z (aad.differentiableAt.restrictScalars ℝ)) using 1
  rw [hs, k19 hp, zero_smul, zero_add,
    ok4 hF aad, heq]
  simp only [smul_apply, map_smul, smul_smul]
theorem tQh
    {F : ℂ → E} {A L : ℂ → E →L[ℂ] E} {z : ℂ}
    (hF : Ql ℝ F z) (hL : Ql ℝ L z)
    (hunit : IsUnit (L z)) (heq : ahO F z = A z (F z)) :
    ahO (fun w => L w (F w)) z =
      ((ahO L z + L z * A z) * Ring.inverse (L z)) (L z (F z)) := by
  rw [h4d hL hF, heq]
  have hinv : Ring.inverse (L z) (L z (F z)) = F z := by
    change (Ring.inverse (L z) * L z) (F z) = F z
    rw [Ring.inverse_mul_cancel _ hunit]
    rfl
  change _ = (ahO L z + L z * A z) (Ring.inverse (L z) (L z (F z)))
  rw [hinv]
  rfl
end PoincareMT.atB
end
end
section
open Set Metric MeasureTheory Complex
open scoped Topology
namespace PoincareMT.avb
private theorem t52 {b : ℝ} (hb : 1 < b) :
    IntegrableOn (fun z : ℂ => ‖z‖ ^ (-b - 1)) (closedBall 0 2)ᶜ := by
  let f : ℝ → ℝ := (Ioi 2).indicator (fun r => r ^ (-b - 1))
  have hbase : Integrable ((Ioi (2 : ℝ)).indicator (fun r => r ^ (-b))) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -b < -1)
      (by norm_num : (0 : ℝ) < 2)).integrable_indicator measurableSet_Ioi
  have hrad : Integrable (fun z : ℂ => f ‖z‖) := by
    rw [integrable_fun_norm_addHaar volume]
    apply hbase.integrableOn.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    by_cases h2 : 2 < r
    · simp only [f, mem_Ioi, indicator, h2, ↓reduceIte, finrank_real_complex,
        Nat.reduceSub, pow_one, smul_eq_mul]
      calc
        r ^ (-b) = r ^ (1 + (-b - 1)) := by congr 1; ring
        _ = r * r ^ (-b - 1) := by rw [Real.rpow_add hr, Real.rpow_one]
    · simp only [f, indicator, mem_Ioi, h2, ↓reduceIte, smul_zero]
  rw [← integrable_indicator_iff isClosed_closedBall.measurableSet.compl]
  apply hrad.congr
  filter_upwards [] with z
  simp only [f, indicator, mem_compl_iff, mem_closedBall_zero_iff, not_le, mem_Ioi]
private theorem t53 {b : ℝ} (hb : 1 < b) (hb2 : b < 2) :
    Integrable (fun z : ℂ => ‖z‖ ^ (-b) / ‖z - 1‖) := by
  let k := fun z : ℂ => ‖z‖ ^ (-b) / ‖z - 1‖
  have hm : AEStronglyMeasurable k volume := by
    apply Measurable.aestronglyMeasurable
    dsimp only [k]
    fun_prop
  have dkQ : IntegrableOn k (ball 0 (1 / 2)) := by
    apply integrableOn_ball_of_norm_le_rpow (by simp) (C := 2) (α := b)
      (by simpa using hb2) _ hm
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    have hz0 := mem_ball_zero_iff.mp hz
    have hl := norm_le_norm_sub_add (1 : ℂ) z
    rw [norm_one, norm_sub_rev] at hl
    have hdist : (1 : ℝ) / 2 ≤ ‖z - 1‖ := by linarith
    have h := div_le_div_of_nonneg_left (Real.rpow_nonneg (norm_nonneg z) (-b))
      (by norm_num : (0 : ℝ) < 1 / 2) hdist
    calc
      ‖k z‖ = ‖z‖ ^ (-b) / ‖z - 1‖ :=
        abs_of_nonneg (by dsimp only [k]; positivity)
      _ ≤ ‖z‖ ^ (-b) / (1 / 2) := h
      _ = 2 * ‖z‖ ^ (-b) := by ring
  have eqH : IntegrableOn k (ball 1 (1 / 2)) := by
    have hi : IntegrableOn (fun z : ℂ => ‖(1 - z)⁻¹‖) (ball 1 (1 / 2)) := by
      have hclosed := (amO.dPi (1 : ℂ)).integrableOn_isCompact
        (isCompact_closedBall (1 : ℂ) (1 / 2))
      exact (hclosed.mono_set ball_subset_closedBall).norm
    apply (hi.const_mul ((1 / 2 : ℝ) ^ (-b))).mono' hm.restrict
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    have hz1 : ‖z - 1‖ < 1 / 2 := by simpa only [mem_ball, dist_eq_norm] using hz
    have hl := norm_le_norm_sub_add (1 : ℂ) z
    rw [norm_one, norm_sub_rev] at hl
    have hz0 : (1 : ℝ) / 2 ≤ ‖z‖ := by linarith
    have hp := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1 / 2)
      hz0 (by linarith : -b ≤ 0)
    have h := div_le_div_of_nonneg_right hp (norm_nonneg (z - 1))
    change |k z| ≤ _
    rw [abs_of_nonneg (show 0 ≤ k z by dsimp only [k]; positivity)]
    simpa only [k, norm_inv, norm_sub_rev (1 : ℂ) z, div_eq_mul_inv] using h
  let K := closedBall (0 : ℂ) 2 \ (ball 0 (1 / 2) ∪ ball 1 (1 / 2))
  have hK : Qp K := (isCompact_closedBall (0 : ℂ) 2).inter_right
    (isOpen_ball.union isOpen_ball).isClosed_compl
  have agG : IntegrableOn k K := by
    apply ContinuousOn.integrableOn_compact hK
    intro z hz
    have hz0 : z ≠ 0 := by
      rintro rfl
      exact hz.2 (Or.inl (mem_ball_self (by norm_num)))
    have hz1 : z - 1 ≠ 0 := by
      intro h
      have heq : z = 1 := sub_eq_zero.mp h
      exact hz.2 (Or.inr (heq ▸ mem_ball_self (by norm_num)))
    exact (((continuous_norm.continuousAt.rpow_const (Or.inl (norm_ne_zero_iff.mpr hz0))).div
      ((continuous_id.sub continuous_const).norm.continuousAt)
      (norm_ne_zero_iff.mpr hz1)).continuousWithinAt)
  have htail : IntegrableOn k (closedBall 0 2)ᶜ := by
    apply ((t52 hb).const_mul 2).mono' hm.restrict
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with z hz
    have hz2 : 2 < ‖z‖ := by simpa only [mem_compl_iff, mem_closedBall_zero_iff, not_le] using hz
    have hz0 : 0 < ‖z‖ := by linarith
    have hl := norm_le_norm_sub_add z (1 : ℂ)
    rw [norm_one] at hl
    have hdist : ‖z‖ / 2 ≤ ‖z - 1‖ := by linarith
    have h := div_le_div_of_nonneg_left (Real.rpow_nonneg hz0.le (-b)) (by positivity) hdist
    have heq : ‖z‖ ^ (-b) / (‖z‖ / 2) = 2 * ‖z‖ ^ (-b - 1) := by
      rw [Real.rpow_sub hz0, Real.rpow_one]
      ring
    simpa only [k, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ ‖z‖ ^ (-b) / ‖z - 1‖), heq] using h
  have hall := ((dkQ.union eqH).union agG).union htail
  have hcover : ((ball (0 : ℂ) (1 / 2) ∪ ball 1 (1 / 2)) ∪ K) ∪ (closedBall 0 2)ᶜ = univ := by
    dsimp only [K]
    ext z
    simp only [mem_union, mem_sdiff, mem_compl_iff, mem_univ, iff_true]
    tauto
  rwa [hcover, integrableOn_univ] at hall
private theorem oq2 (f : ℂ → ℝ) {c : ℂ} (hc : c ≠ 0) :
    (Integrable (fun z => f (c * z)) ↔ Integrable f) ∧
      (∫ z, f (c * z)) = (‖c‖ ^ 2)⁻¹ * ∫ z, f z := by
  let u : ℂ := c / (‖c‖ : ℂ)
  have hr : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hu : ‖u‖ = 1 := by
    simp only [u, norm_div, norm_real, Real.norm_eq_abs, abs_of_pos hr,
      div_self hr.ne']
  have hu0 : u ≠ 0 := by
    intro h
    simp only [h, norm_zero, zero_ne_one] at hu
  let R : ℂ ≃ₗᵢ[ℝ] ℂ :=
    { (LinearEquiv.smulOfNeZero ℂ ℂ u hu0).restrictScalars ℝ with
      norm_map' := by
        intro z
        change ‖u * z‖ = ‖z‖
        rw [norm_mul, hu, one_mul] }
  have heq (z : ℂ) : ‖c‖ • R z = c * z := by
    change (‖c‖ : ℂ) * ((c / (‖c‖ : ℂ)) * z) = c * z
    field_simp [ofReal_ne_zero.mpr hr.ne']
  have hR := R.measurePreserving
  have oq3 := R.toHomeomorph.measurableEmbedding
  constructor
  · have h := hR.integrable_comp_emb oq3 (g := fun z : ℂ => f (‖c‖ • z))
    simpa +instances only [Function.comp_def, heq] using!
      h.trans (integrable_comp_smul_iff volume f hr.ne')
  · calc
      _ = ∫ z : ℂ, f (‖c‖ • R z) := by simp only [heq]
      _ = ∫ z : ℂ, f (‖c‖ • z) := by
        simpa +instances only using! hR.integral_comp oq3 (fun z : ℂ => f (‖c‖ • z))
      _ = _ := by
        simpa only [finrank_real_complex, smul_eq_mul] using
          (Measure.integral_comp_smul_of_nonneg volume f ‖c‖ (hR := hr.le))
theorem t48 {b : ℝ} (hb : 1 < b) (hb2 : b < 2) :
    ∃ C > 0, ∀ x w : ℂ, x ≠ w →
      Integrable (fun z : ℂ => ‖x - z‖ ^ (-b) / ‖z - w‖) ∧
      (∫ z : ℂ, ‖x - z‖ ^ (-b) / ‖z - w‖) ≤ C * ‖w - x‖ ^ (1 - b) := by
  let k := fun z : ℂ => ‖z‖ ^ (-b) / ‖z - 1‖
  let I := ∫ z, k z
  have hk : Integrable k := t53 hb hb2
  have hI : 0 ≤ I := integral_nonneg (fun _ => by dsimp only [k]; positivity)
  refine ⟨I + 1, by positivity, ?_⟩
  intro x w hxw
  let c := w - x
  let f := fun z : ℂ => ‖x - z‖ ^ (-b) / ‖z - w‖
  have hc : c ≠ 0 := sub_ne_zero.mpr hxw.symm
  have hr : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hpoint (z : ℂ) : f (x + c * z) = (‖c‖ ^ (-b) / ‖c‖) * k z := by
    have hl : x - (x + c * z) = -(c * z) := by ring
    have hh : x + c * z - w = c * (z - 1) := by dsimp only [c]; ring
    dsimp only [f, k]
    rw [hl, hh, norm_neg, norm_mul, norm_mul, Real.mul_rpow (norm_nonneg c) (norm_nonneg z)]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have b5g : Integrable (fun z => f (x + z)) := by
    apply (oq2 (fun z => f (x + z)) hc).1.mp
    simpa only [hpoint] using hk.const_mul (‖c‖ ^ (-b) / ‖c‖)
  have hf : Integrable f := by
    simpa only [add_neg_cancel_left] using b5g.comp_add_left (-x)
  refine ⟨hf, ?_⟩
  have apo : (∫ z, f (x + c * z)) = (‖c‖ ^ 2)⁻¹ * ∫ z, f z := by
    rw [(oq2 (fun z => f (x + z)) hc).2, integral_add_left_eq_self f x]
  have jg : ‖c‖ ^ 2 * (‖c‖ ^ (-b) / ‖c‖) = ‖c‖ ^ (1 - b) := by
    calc
      _ = ‖c‖ * ‖c‖ ^ (-b) := by field_simp
      _ = ‖c‖ ^ (1 + (-b)) := by rw [Real.rpow_add hr, Real.rpow_one]
      _ = _ := by rw [sub_eq_add_neg]
  have adD : (∫ z, f z) = ‖c‖ ^ (1 - b) * I := by
    calc
      _ = ‖c‖ ^ 2 * ((‖c‖ ^ 2)⁻¹ * ∫ z, f z) := by field_simp
      _ = ‖c‖ ^ 2 * ∫ z, f (x + c * z) := by rw [apo]
      _ = ‖c‖ ^ 2 * ((‖c‖ ^ (-b) / ‖c‖) * I) := by
        simp_rw [hpoint, integral_const_mul]
        rfl
      _ = _ := by rw [← mul_assoc, jg]
  change (∫ z, f z) ≤ (I + 1) * ‖c‖ ^ (1 - b)
  rw [adD, mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hr.le _)
end PoincareMT.avb
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace PoincareMT.avb
theorem opB {c : ℝ → lQ} {I : Set ℝ} {s : ℝ}
    (hI : IsOpen I) (hs : s ∈ I) (hc : Qh ℝ ∞ c I) (hder : deriv c s ≠ 0) :
    ∃ (j : Fin 3) (J : Set ℝ) (E : Ja lQ lQ),
      IsOpen J ∧ s ∈ J ∧ J ⊆ I ∧ c s ∈ E.source ∧ (0 : lQ) ∈ E.target ∧
      MapsTo c J E.source ∧ Qh ℝ ∞ E E.source ∧
      Qh ℝ ∞ E.symm E.target ∧
      (∀ t ∈ J, E (c t) = (t - s) • EuclideanSpace.basisFun (Fin 3) ℝ j) ∧
      (∀ y ∈ E.target, s + y j ∈ J ∧
        E.symm y = c (s + y j) +
          (y - y j • EuclideanSpace.basisFun (Fin 3) ℝ j)) := by
  obtain ⟨j, hj⟩ : ∃ j : Fin 3, deriv c s j ≠ 0 := by
    by_contra h
    push Not at h
    apply hder
    ext j
    exact h j
  let b := EuclideanSpace.basisFun (Fin 3) ℝ j
  let pr : lQ →L[ℝ] ℝ := EuclideanSpace.proj j
  let h := fun t : ℝ => c t j
  have hhc : Qh ℝ ∞ h I := pr.contDiff.comp_contDiffOn hc
  have hds : deriv h s = deriv c s j :=
    (pr.hasFDerivAt.comp_hasDerivAt s
      (((hc s hs).contDiffAt (hI.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt).deriv
  obtain ⟨e, he, hse, heI, _hene, bdi⟩ :=
    atB.k2t hI hs hhc (by rwa [hds])
  let U : Set lQ := pr ⁻¹' e.target
  let V : Set lQ := (fun y => s + pr y) ⁻¹' e.source
  let sigma := fun q : lQ => e.symm (pr q)
  let X := fun q : lQ => (sigma q - s) • b + (q - c (sigma q))
  let P := fun y : lQ => c (s + pr y) + (y - pr y • b)
  have hb : b j = 1 := by simp [b, EuclideanSpace.basisFun_apply]
  have hU : IsOpen U := e.open_target.preimage pr.continuous
  have hV : IsOpen V := e.open_source.preimage (continuous_const.add pr.continuous)
  have hsig : Qh ℝ ∞ sigma U :=
    bdi.comp pr.contDiff.contDiffOn (fun _ hz => hz)
  have dPg (q : lQ) (hq : q ∈ U) : sigma q ∈ e.source := e.map_target hq
  have t2p : Qh ℝ ∞ (fun q => c (sigma q)) U :=
    hc.comp hsig (fun q hq => heI (dPg q hq))
  have hX : Qh ℝ ∞ X U :=
    (hsig.sub contDiffOn_const).smul contDiffOn_const |>.add (contDiffOn_id.sub t2p)
  have hP : Qh ℝ ∞ P V :=
    (hc.comp (contDiff_const.add pr.contDiff).contDiffOn (fun _ hy => heI hy)).add
      (contDiffOn_id.sub (pr.contDiff.contDiffOn.smul contDiffOn_const))
  have u7 (t : ℝ) (ht : t ∈ e.source) : sigma (c t) = t := by
    change e.symm (h t) = t
    rw [← he]
    exact e.left_inv ht
  have jU (q : lQ) (hq : q ∈ U) : c (sigma q) j = q j := by
    have hh := e.right_inv hq
    change e (e.symm (pr q)) = pr q at hh
    rw [he] at hh
    exact hh
  have hXj (q : lQ) (hq : q ∈ U) : X q j = sigma q - s := by
    change ((sigma q - s) • b + (q - c (sigma q))) j = _
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      hb, mul_one, jU q hq, sub_self, add_zero]
  have hPj (y : lQ) : P y j = c (s + pr y) j := by
    change (c (s + pr y) + (y - pr y • b)) j = _
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hb, mul_one]
    change c (s + pr y) j + (y j - y j) = _
    ring
  have hXV : MapsTo X U V := by
    intro q hq
    change s + X q j ∈ e.source
    rw [hXj q hq, add_sub_cancel]
    exact dPg q hq
  have hPU : MapsTo P V U := by
    intro y hy
    change P y j ∈ e.target
    rw [hPj]
    change h (s + pr y) ∈ e.target
    rw [← he]
    exact e.map_source hy
  have hPX (q : lQ) (hq : q ∈ U) : P (X q) = q := by
    change c (s + X q j) + (X q - X q j • b) = q
    rw [hXj q hq, add_sub_cancel]
    dsimp only [X]
    abel
  have hXP (y : lQ) (hy : y ∈ V) : X (P y) = y := by
    have t2q : sigma (P y) = s + pr y := by
      change e.symm (P y j) = _
      rw [hPj]
      change e.symm (h (s + pr y)) = _
      rw [← he]
      exact e.left_inv hy
    change (sigma (P y) - s) • b + (P y - c (sigma (P y))) = y
    rw [t2q, add_sub_cancel_left]
    dsimp only [P]
    abel
  let E : Ja lQ lQ := {
    toPartialEquiv := {
      toFun := X
      invFun := P
      source := U
      target := V
      map_source' := hXV
      map_target' := hPU
      left_inv' := hPX
      right_inv' := hXP }
    open_source := hU
    open_target := hV
    continuousOn_toFun := hX.continuousOn
    continuousOn_invFun := hP.continuousOn }
  have hcU : MapsTo c e.source U := by
    intro t ht
    change h t ∈ e.target
    rw [← he]
    exact e.map_source ht
  refine ⟨j, e.source, E, e.open_source, hse, heI, hcU hse, ?_, hcU, hX, hP, ?_, ?_⟩
  · change s + pr 0 ∈ e.source
    simpa only [map_zero, add_zero] using hse
  · intro t ht
    change (sigma (c t) - s) • b + (c t - c (sigma (c t))) = _
    rw [u7 t ht, sub_self, add_zero]
  · intro y hy
    exact ⟨hy, rfl⟩
end PoincareMT.avb
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {M : Type u} [Qc M] [T2Space M]
  [SecondCountableTopology M] [Qe lQ M]
  [Qf (𝓡 3) ∞ M]
theorem onx (aoN : aLi.{u})
    (g : RiemannianMetric 3 M) (D : aO g)
    (compact : Qp (Set.univ : Set M))
    (Gamma : Qy abk (yW (M := M)))
    (aag : a0w Gamma) (z : abk) :
    Nonempty (fDC g (Gamma z)) := by
  obtain ⟨N, _, hN⟩ := (aoN.2.1 M g D compact).h5e Gamma aag 1 zero_lt_one
  obtain ⟨A, _⟩ := hN N le_rfl
  exact ⟨A.ony z⟩
theorem jsv (aoN : aLi.{u})
    {a b : ℝ} {F : bY 3 M (Set.Icc a b)}
    (compact : Qp (Set.univ : Set M))
    {Gamma : Qy abk (yW (M := M))}
    {zeta circumference : ℝ} {P : oY.ac5 F circumference}
    {A : cGY F Gamma zeta} (S : ept P A)
    (t : Set.Icc a b) (z : abk) :
    Nonempty (aok (F.metric t) (S.projected t z)) := by
  obtain ⟨D⟩ := onx aoN (F.metric t) (F.connection t)
    compact (S.projected t) (S.hOl t) z
  exact D.nonempty
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {M : Type u} [Qc M]
  [Qe lQ M] [Qf (𝓡 3) ∞ M]
  {a b : ℝ} {F : bY 3 M (Set.Icc a b)}
  {G : bbY F}
  {Gamma : Qy abk (yW (M := M))}
  {zeta circumference : ℝ} {h : 0 < circumference}
  {approximation : cGY F Gamma zeta}
  (S : ept (G.product circumference h) approximation)
theorem orW (evolution : h6q G)
    (z w : abk)
    (A : agw ((G.product circumference h).flow.metric a)
      (aOo (G.product circumference h)
        (qo (approximation.family z)))
      (aOo (G.product circumference h)
        (qo (approximation.family w)))) :
    jua G h (S.curve z) (S.curve w) := by
  have hab : a ≤ b := by
    obtain ⟨t, ht⟩ := F.nontrivial.nonempty
    exact ht.1.trans ht.2
  have ha : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  apply evolution.curves circumference h (S.curve z) (S.curve w)
    (b0q (S.shrinking z)) (b0q (S.shrinking w))
    (S.ckY z a ha) (S.ckY w a ha) (S.degree_one z a ha) (S.degree_one w a ha)
  simpa only [S.cGZ] using A
theorem t8Q
    (projection : ∀ t ∈ Set.Icc a b,
      h5d (G.product circumference h) t)
    (disks : ∀ t ∈ Set.Icc a b,
      d51 (G.product circumference h) t)
    (z w : abk)
    (E : jua G h (S.curve z) (S.curve w))
    (t : Set.Icc a b)
    (D : aok (F.metric t) (S.projected t z)) :
    |als (F.metric t) (S.projected t w) -
      als (F.metric t) (S.projected t z)| ≤
        bLC (G.product circumference h) (S.curve z) (S.curve w) t := by
  apply le_csInf
  · obtain ⟨A⟩ := E.nonempty t t.2
    exact ⟨A.area, A, rfl⟩
  · rintro area ⟨A, rfl⟩
    obtain ⟨_, _, aeW⟩ := onr (projection t t.2)
      (disks t t.2 _ _ A _ _ (S.fHl t z) (S.fHl t w)) D
    exact aeW
theorem orX
    (z w : abk)
    (E : jua G h (S.curve z) (S.curve w))
    (A : agw ((G.product circumference h).flow.metric a)
      (aOo (G.product circumference h)
        (qo (approximation.family z)))
      (aOo (G.product circumference h)
        (qo (approximation.family w))))
    (t : Set.Icc a b) :
    bLC (G.product circumference h) (S.curve z) (S.curve w) t ≤
      Real.exp (5 * G.K0 * ((t : ℝ) - a)) * A.area := by
  have ha : a ∈ Set.Icc a b := ⟨le_rfl, t.2.1.trans t.2.2⟩
  have hstart : bLC (G.product circumference h)
      (S.curve z) (S.curve w) a ≤ A.area := by
    simp only [bLC, S.cGZ]
    have hb := E.bounded_below a ha
    simp only [S.cGZ] at hb
    exact csInf_le hb ⟨A, rfl⟩
  have an1 := E.exponential a t ha t.2 t.2.1
  norm_num at an1
  exact an1.trans (mul_le_mul_of_nonneg_left hstart (Real.exp_nonneg _))
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {M : Type u} [Qc M]
  [Qe lQ M] [Qf (𝓡 3) ∞ M]
  {a b : ℝ} {F : bY 3 M (Set.Icc a b)}
  {G : bbY F}
  {Gamma : Qy abk (yW (M := M))}
  {mu : ℝ}
theorem t76 (net : oso G Gamma mu)
    (cutoff : abk → ℝ) (aix : ∀ i, 0 < cutoff (net.nodes i)) :
    ∃ circumference : ℝ, 0 < circumference ∧ circumference < 1 ∧
      circumference < net.gtJ ∧
        ∀ i, circumference < cutoff (net.nodes i) := by
  classical
  let bounds : Finset ℝ := insert 1 (insert net.gtJ
    (Finset.univ.image (fun i => cutoff (net.nodes i))))
  have hne : bounds.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  have mo : ∀ x ∈ bounds, 0 < x := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact zero_lt_one
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact net.osp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact aix i
  have hmin : 0 < bounds.min' hne := mo _ (Finset.min'_mem _ _)
  have hlt : ∀ x ∈ bounds, bounds.min' hne / 2 < x := by
    intro x hx
    exact (half_lt_self hmin).trans_le (Finset.min'_le _ _ hx)
  refine ⟨bounds.min' hne / 2, half_pos hmin, hlt 1 ?_,
    hlt net.gtJ ?_, fun i => hlt (cutoff (net.nodes i)) ?_⟩
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff
namespace PoincareMT
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qb ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {D : aO g} {N : ℕ}
theorem aO2.tCf (polygon : aO2 g D N)
    (hN : 0 < N) (j : ℤ) :
    ∃ i : Fin N, ∀ s ∈ Set.Icc 0 (agY N),
      polygon.map ((j : ℝ) * agY N + s) = (polygon.side i).map s := by
  let i : Fin N := ⟨j.natMod N, Int.natMod_lt hN.ne'⟩
  have tCg : (i.val : ℤ) = j % (N : ℤ) :=
    Int.natCast_toNat_eq_self.mpr (Int.emod_nonneg j (by exact_mod_cast hN.ne'))
  have hdecomp : (j : ℝ) = (i.val : ℝ) + ((j / (N : ℤ) : ℤ) : ℝ) * (N : ℝ) := by
    have hz : j = (i.val : ℤ) + j / (N : ℤ) * (N : ℤ) := by
      rw [tCg]
      exact (Int.emod_add_ediv_mul j N).symm
    exact_mod_cast hz
  refine ⟨i, fun s hs => ?_⟩
  have p8 : (N : ℝ) * agY N = c9 := bLm hN
  have hshift : (j : ℝ) * agY N + s =
      (i.val : ℝ) * agY N + s + ((j / (N : ℤ) : ℤ) : ℝ) * c9 := by
    rw [hdecomp, ← p8]
    ring
  rw [hshift, polygon.periodic.int_mul (j / (N : ℤ))]
  exact polygon.d42 i s hs
theorem kWz (polygon : aO2 g D N) (hN : 0 < N) :
    Function.Periodic (aZx polygon) c9 := by
  intro x
  change polygon.map (aM1 N (x + c9)) = polygon.map (aM1 N x)
  rw [kWs hN, polygon.periodic]
theorem gqY (polygon : aO2 g D N) (hN : 0 < N) :
    Jb 𝓘(ℝ, ℝ) (𝓡 n) ∞ (aZx polygon) := by
  classical
  have dOq : ∀ j : ℤ, ∃ alpha : ℝ → M,
      (∀ s ∈ Set.Icc 0 (agY N), Qn 𝓘(ℝ, ℝ) (𝓡 n) ∞ alpha s) ∧
      ∀ s ∈ Set.Icc 0 (agY N),
        polygon.map ((j : ℝ) * agY N + s) = alpha s := by
    intro j
    obtain ⟨i, hi⟩ := polygon.tCf hN j
    refine ⟨(polygon.side i).map, ?_, hi⟩
    intro s hs
    exact (polygon.side i).smooth.contMDiffAt
      ((polygon.side i).aHN.mem_nhds ((polygon.side i).adn hs))
  choose alpha aal bId using dOq
  change Jb 𝓘(ℝ, ℝ) (𝓡 n) ∞ (polygon.map ∘ aM1 N)
  exact tCh (𝓡 n) (bve hN) alpha aal bId
    (gqR N) (fHp hN) (hO6 hN)
    (fun j _ hi => tCi hN hi j)
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped ContDiff intervalIntegral
namespace PoincareMT
theorem tB9 {N : ℕ} (hN : 0 < N) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 < B) (t : ℝ) :
    (∫ x in t..(t + agY N),
      A * B * |deriv (aPH N) x| / (A ^ 2 * aPH N x ^ 2 + B ^ 2)) ≤
      Real.pi := by
  have p8 := hOX hN
  have hfun : (fun x => aPH N (x + agY N)) = aPH N :=
    funext p8
  have eK8 : Function.Periodic (deriv (aPH N)) (agY N) := by
    intro x
    rw [← deriv_comp_add_const, hfun]
  have hdensity : Function.Periodic
      (fun x => A * B * |deriv (aPH N) x| /
        (A ^ 2 * aPH N x ^ 2 + B ^ 2)) (agY N) := by
    intro x
    dsimp only
    rw [p8 x, eK8 x]
  rw [hdensity.intervalIntegral_add_eq t 0, zero_add]
  apply intervalIntegral.tCa
    ((d45 N).of_le (by simp)) (bve hN) hA hB
  · simpa using fHo hN 0 0
  · exact fun x _ => odW hN x
  · exact odX hN
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qb ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {a b T : ℝ} (F : bY n M (Icc a b)) (c : ℝ → ℝ → M)
theorem tPu (hc : akG F c (Icc a T))
    (hT : a < T) {K0 K1 K2 : ℝ} (hK0 : 0 ≤ K0) (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2)
    (tPA : ∀ epsilon : ℝ, 0 < epsilon → ∀ t ∈ Ioo a T, ∀ x,
      Ql ℝ (fun s => ati F c epsilon s x) t)
    (tPB : ∀ epsilon : ℝ, 0 < epsilon → ∀ t ∈ Ioo a T, ∀ x,
      deriv (fun s => ati F c epsilon s x) t ≤
        am2 F c t (ati F c epsilon t) x +
          ah2 F c t x ^ 3 +
          aAS K0 K1 K2 * (ati F c epsilon t x + 1))
    (okK : ∀ t ∈ Ioo a T,
      Qj (aik F c)
        (-(∫ x in (0 : ℝ)..c9,
          (abB F c t x + ajm F c t x) * oc F c t x)) t)
    (okL : ∀ t ∈ Ioo a T,
      deriv (aik F c) t +
          (∫ x in (0 : ℝ)..c9, abB F c t x * oc F c t x) ≤
        K2 * aik F c t)
    (tPC : ∀ s t : ℝ, s ∈ Ioo a T → t ∈ Ioo a T → s ≤ t →
      aDk F c t - aDk F c s ≤
        ∫ r in s..t, (aAS K0 K1 K2 + K2) * aDk F c r +
          aAS K0 K1 K2 * aik F c r) :
    dlE F c T K0 K1 K2 := by
  have hL := tPr F c hc hT
  have c9k := tPs F c hc hT
  have tPD := okJ F c hc hT
  have okM (t : ℝ) :
      0 ≤ ∫ x in (0 : ℝ)..c9, abB F c t x * oc F c t x :=
    intervalIntegral.integral_nonneg_of_forall (by unfold c9; positivity)
      (fun x => mul_nonneg (oY.bOJ F c t x) (oY.aPJ F c t x))
  have d5S (t : ℝ) (ht : t ∈ Ioo a T) :
      Qj (aik F c) (deriv (aik F c) t) t :=
    (okK t ht).differentiableAt.hasDerivAt
  have biT (t : ℝ) (ht : t ∈ Ioo a T) :
      deriv (aik F c) t ≤ K2 * aik F c t := by
    linarith [okL t ht, okM t]
  have ajC : ∀ s t : ℝ, s ∈ Icc a T → t ∈ Icc a T → s ≤ t →
      aDk F c t - aDk F c s ≤
        ∫ r in s..t, (aAS K0 K1 K2 + K2) * aDk F c r +
          aAS K0 K1 K2 * aik F c r := by
    intro s t hs ht hst
    exact intervalIntegral.tK6 hT c9k
      ((continuousOn_const.mul c9k).add (continuousOn_const.mul hL))
      tPC hs ht hst
  have hC : 0 ≤ aAS K0 K1 K2 := by
    unfold aAS aPK
    positivity
  have hsum : ∀ s t : ℝ, s ∈ Icc a T → t ∈ Icc a T → s ≤ t →
      (aDk F c t + aik F c t) -
          (aDk F c s + aik F c s) ≤
        ∫ r in s..t, (aAS K0 K1 K2 + K2) *
          (aDk F c r + aik F c r) := by
    intro s t hs ht hst
    have hsub : Icc s t ⊆ Icc a T := Icc_subset_Icc hs.1 ht.2
    have hsub' : Ioo s t ⊆ Ioo a T := Ioo_subset_Ioo hs.1 ht.2
    have fdv := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hst (hL.mono hsub)
      (fun r hr => (d5S r (hsub' hr)).hasDerivWithinAt)
      (continuousOn_const.mul (hL.mono hsub)).integrableOn_Icc
      (fun r hr => biT r (hsub' hr))
    change aik F c t - aik F c s ≤ ∫ r in s..t, K2 * aik F c r at fdv
    have tPE : Qg (fun r =>
        (aAS K0 K1 K2 + K2) * aDk F c r +
          aAS K0 K1 K2 * aik F c r) (Icc s t) :=
      (continuousOn_const.mul (c9k.mono hsub)).add
        (continuousOn_const.mul (hL.mono hsub))
    have tPF : Qg (fun r => K2 * aik F c r) (Icc s t) :=
      continuousOn_const.mul (hL.mono hsub)
    have hint : (∫ r in s..t,
        (aAS K0 K1 K2 + K2) * aDk F c r +
          aAS K0 K1 K2 * aik F c r) +
        (∫ r in s..t, K2 * aik F c r) =
        ∫ r in s..t, (aAS K0 K1 K2 + K2) *
          (aDk F c r + aik F c r) := by
      rw [← intervalIntegral.integral_add
        (ContinuousOn.intervalIntegrable_of_Icc hst tPE)
        (ContinuousOn.intervalIntegrable_of_Icc hst tPF)]
      apply intervalIntegral.integral_congr
      intro r _
      dsimp only
      ring
    linarith [ajC s t hs ht hst]
  refine {
    gqO := hL
    fcs := c9k
    kWg := fun epsilon hepsilon t _ x => oY.d5I F c hepsilon t x
    kWh := tPA
    hOw := tPB
    joI := okK
    joJ := ajC
    joK := fun s t hs ht hst =>
      Poincare.acI.jqI hL d5S biT hs ht hst
    kWi := fun s t hs ht hst =>
      Poincare.acI.tK7 (add_nonneg hC hK2)
        (c9k.add hL) hsum hs ht hst
    boa := tPt F c hc hT
    jhp := ?_ }
  exact Poincare.acI.tK8 hT.le hK2 hL tPD d5S
    okL (fun t _ => okM t) (oY.length_nonneg F c T)
end PoincareMT.u9
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle
open scoped Manifold ContDiff Bundle Topology
namespace Poincare.Manifold
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qb ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {X : ℝ → (x : M) → Qa (𝓡 n) x}
structure cd5
    (X : ℝ → (x : M) → Qa (𝓡 n) x)
    (V : Set M) (I : Set ℝ) (Φ : ℝ × M → M) : Prop where
  smooth : Qd (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ Φ (I ×ˢ V)
  orbit : ∀ y ∈ V, ∀ t ∈ I, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 n) (fun r => Φ (r, y)) t
    ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (Φ (t, y))))
omit [Qf (𝓡 n) ∞ M] in
theorem cd5.mono
    {V W : Set M} {I J : Set ℝ} {Φ : ℝ × M → M}
    (h : cd5 X V I Φ) (hW : W ⊆ V) (hJ : J ⊆ I) :
    cd5 X W J Φ :=
  ⟨h.smooth.mono (prod_mono hJ hW), fun y hy t ht => h.orbit y (hW hy) t (hJ ht)⟩
omit [Qf (𝓡 n) ∞ M] in
theorem cd5.kFF
    {V : Set M} {I : Set ℝ} {Φ : ℝ × M → M}
    (h : cd5 X V I Φ) {y : M} (hy : y ∈ V) :
    Qd 𝓘(ℝ, ℝ) (𝓡 n) ∞ (fun t => Φ (t, y)) I :=
  h.smooth.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn (fun _ ht => ⟨ht, hy⟩)
theorem cd5.glue [T2Space M]
    {J I L : Set ℝ}
    (hX : Qd (𝓘(ℝ, ℝ).prod (𝓡 n)) ((𝓡 n).prod (𝓡 n)) 1
      (fun tx : ℝ × M => (⟨tx.2, X tx.1 tx.2⟩ : TangentBundle (𝓡 n) M))
      (J ×ˢ univ))
    (hI : IsOpen I) (hcI : Convex ℝ I) (hIJ : I ⊆ J)
    (hL : IsOpen L) (hcL : Convex ℝ L)
    {V : Set M} (hV : IsOpen V) {s : ℝ} {Φ Ψ : ℝ × M → M}
    (hΦ : cd5 X V I Φ)
    (hΨ : cd5 X V L Ψ)
    (hs : s ∈ I ∩ L) (he : ∀ y ∈ V, Φ (s, y) = Ψ (s, y)) :
    ∃ Ξ : ℝ × M → M, cd5 X V (I ∪ L) Ξ ∧
      EqOn Ξ Φ (I ×ˢ V) ∧ EqOn Ξ Ψ (L ×ˢ V) := by
  classical
  let Ξ : ℝ × M → M := fun p => if p.1 ∈ I then Φ p else Ψ p
  have heΦ : EqOn Ξ Φ (I ×ˢ V) := fun _ hp => if_pos hp.1
  have heΨ : EqOn Ξ Ψ (L ×ˢ V) := by
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    by_cases htI : t ∈ I
    · change (if t ∈ I then Φ (t, y) else Ψ (t, y)) = Ψ (t, y)
      rw [if_pos htI]
      exact fCi (hI.inter hL)
        (hcI.inter hcL).isPreconnected
        (hX.mono (prod_mono (inter_subset_left.trans hIJ) subset_rfl))
        (fun r hr => hΦ.orbit y hy r hr.1)
        (fun r hr => hΨ.orbit y hy r hr.2) hs (he y hy) ⟨htI, ht⟩
    · exact if_neg htI
  have hlocal {D : Set ℝ} (hD : IsOpen D) {F : ℝ × M → M}
      (hF : cd5 X V D F)
      (heF : EqOn Ξ F (D ×ˢ V)) :
      cd5 X V D Ξ := by
    refine ⟨?_, ?_⟩
    · rintro ⟨t, y⟩ ⟨ht, hy⟩
      have hev : Ξ =ᶠ[𝓝 (t, y)] F :=
        Filter.Eventually.mono ((hD.prod hV).mem_nhds ⟨ht, hy⟩) (fun _ hp => heF hp)
      exact ((hF.smooth.contMDiffAt ((hD.prod hV).mem_nhds ⟨ht, hy⟩)).congr_of_eventuallyEq
        hev).contMDiffWithinAt
    · intro y hy t ht
      have hev : (fun r => Ξ (r, y)) =ᶠ[𝓝 t] (fun r => F (r, y)) :=
        Filter.Eventually.mono (hD.mem_nhds ht) (fun r hr => heF ⟨hr, hy⟩)
      have heval : Ξ (t, y) = F (t, y) := heF ⟨ht, hy⟩
      apply ((hF.orbit y hy t ht).congr_of_eventuallyEq hev).congr_mfderiv
      rw [heval]
  have hleft := hlocal hI hΦ heΦ
  have hright := hlocal hL hΨ heΨ
  refine ⟨Ξ, ⟨?_, ?_⟩, heΦ, heΨ⟩
  · rintro ⟨t, y⟩ ⟨ht | ht, hy⟩
    · exact (hleft.smooth.contMDiffAt ((hI.prod hV).mem_nhds ⟨ht, hy⟩)).contMDiffWithinAt
    · exact (hright.smooth.contMDiffAt ((hL.prod hV).mem_nhds ⟨ht, hy⟩)).contMDiffWithinAt
  · intro y hy t ht
    rcases ht with ht | ht
    · exact hleft.orbit y hy t ht
    · exact hright.orbit y hy t ht
omit [Qf (𝓡 n) ∞ M] in
theorem cd5.restart
    {V W : Set M} {I L : Set ℝ} {s : ℝ} {Φ Ψ : ℝ × M → M}
    (hV : IsOpen V) (hW : IsOpen W) (hI : IsOpen I) (hL : IsOpen L) (hs : s ∈ I)
    (hΦ : cd5 X V I Φ)
    (hΨ : cd5 X W L Ψ) :
    IsOpen (V ∩ (fun y => Φ (s, y)) ⁻¹' W) ∧
      cd5 X (V ∩ (fun y => Φ (s, y)) ⁻¹' W)
        L (fun p => Ψ (p.1, Φ (s, p.2))) := by
  have sO (y : M) (hy : y ∈ V) :
      Qn (𝓡 n) (𝓡 n) ∞ (fun z => Φ (s, z)) y :=
    (hΦ.smooth.contMDiffAt ((hI.prod hV).mem_nhds ⟨hs, hy⟩)).comp y
      (contMDiffAt_const.prodMk contMDiffAt_id)
  refine ⟨(show ContinuousOn (fun y => Φ (s, y)) V from
    fun y hy => (sO y hy).continuousAt.continuousWithinAt).isOpen_inter_preimage hV hW,
    ⟨?_, ?_⟩⟩
  · rintro ⟨t, y⟩ ⟨ht, hy⟩
    have kJ : Qn (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞
        (fun p : ℝ × M => Φ (s, p.2)) (t, y) :=
      (hΦ.smooth.contMDiffAt ((hI.prod hV).mem_nhds
        (show (s, y) ∈ I ×ˢ V from ⟨hs, hy.1⟩))).comp
          (t, y) (contMDiffAt_const.prodMk contMDiffAt_snd)
    exact ((hΨ.smooth.contMDiffAt ((hL.prod hW).mem_nhds
      (show (t, Φ (s, y)) ∈ L ×ˢ W from ⟨ht, hy.2⟩))).comp
      (t, y) (contMDiffAt_fst.prodMk kJ)).contMDiffWithinAt
  · exact fun y hy t ht => hΨ.orbit _ hy.2 t ht
end Poincare.Manifold
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle
open scoped Manifold ContDiff Bundle Topology
namespace Poincare.Manifold
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qb ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
private theorem soB
    {J : Set ℝ} (hJ : IsOpen J)
    {X : ℝ → (x : M) → Qa (𝓡 n) x}
    (hX : Qd (𝓘(ℝ, ℝ).prod (𝓡 n)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun tx : ℝ × M => (⟨tx.2, X tx.1 tx.2⟩ : TangentBundle (𝓡 n) M))
      (J ×ˢ univ))
    {s : ℝ} (hs : s ∈ J) (p : M) :
    ∃ (N : Set (ℝ × M)) (δ : ℝ), IsOpen N ∧ (s, p) ∈ N ∧ 0 < δ ∧
      ∀ z ∈ N, ∃ (V : Set M) (Φ : ℝ × M → M),
        IsOpen V ∧ z.2 ∈ V ∧ Ioo (z.1 - δ) (z.1 + δ) ⊆ J ∧
        Qd (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ Φ
          (Ioo (z.1 - δ) (z.1 + δ) ×ˢ V) ∧
        (∀ y ∈ V, Φ (z.1, y) = y) ∧
        (∀ y ∈ V, ∀ t ∈ Ioo (z.1 - δ) (z.1 + δ),
          HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 n) (fun r => Φ (r, y)) t
            ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (Φ (t, y))))) := by
  obtain ⟨V, ε, Φ, hV, hpV, hε, hεJ, hΦ, hi, adR⟩ :=
    nLC hJ hX hs p
  have hsε : s ∈ Ioo (s - ε) (s + ε) := ⟨by linarith, by linarith⟩
  obtain ⟨W, ψ, hW, soD, hψ, hright⟩ :=
    nLD isOpen_Ioo hV hΦ hsε hi hpV
  have hWn := hW.mem_nhds soD
  rw [nhds_prod_eq] at hWn
  obtain ⟨T₀, hT₀, U₀, hU₀, hTU⟩ := Filter.mem_prod_iff.mp hWn
  obtain ⟨T, g50, hT, hsT⟩ := mem_nhds_iff.mp hT₀
  obtain ⟨U, kFD, hU, hpU⟩ := mem_nhds_iff.mp hU₀
  let N := (T ∩ Ioo (s - ε / 2) (s + ε / 2)) ×ˢ U
  have hNW : N ⊆ W := fun z hz => hTU ⟨g50 hz.1.1, kFD hz.2⟩
  refine ⟨N, ε / 2, (hT.inter isOpen_Ioo).prod hU,
    ⟨⟨hsT, by constructor <;> linarith⟩, hpU⟩, by positivity, ?_⟩
  rintro ⟨r, x⟩ ⟨hr, hx⟩
  have kFE (y : M) (hy : y ∈ U) := hright (r, y) (hNW ⟨hr, hy⟩)
  have soE : Qd (𝓡 n) (𝓡 n) ∞ (fun y => ψ (r, y)) U :=
    hψ.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
      (fun y hy => hNW ⟨hr, hy⟩)
  have hsub : Ioo (r - ε / 2) (r + ε / 2) ⊆ Ioo (s - ε) (s + ε) := by
    intro t ht
    constructor <;> linarith [hr.2.1, hr.2.2, ht.1, ht.2]
  refine ⟨U, fun z => Φ (z.1, ψ (r, z.2)), hU, hx, hsub.trans hεJ, ?_, ?_, ?_⟩
  · exact hΦ.comp
      (contMDiff_fst.contMDiffOn.prodMk
        (soE.comp contMDiff_snd.contMDiffOn (fun z hz => hz.2)))
      (fun z hz => ⟨hsub hz.1, (kFE z.2 hz.2).2.1⟩)
  · exact fun y hy => (kFE y hy).2.2
  · exact fun y hy t ht => adR (ψ (r, y)) (kFE y hy).2.1 t (hsub ht)
theorem soF
    {J : Set ℝ} (hJ : IsOpen J)
    {X : ℝ → (x : M) → Qa (𝓡 n) x}
    (hX : Qd (𝓘(ℝ, ℝ).prod (𝓡 n)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun tx : ℝ × M => (⟨tx.2, X tx.1 tx.2⟩ : TangentBundle (𝓡 n) M))
      (J ×ˢ univ))
    {K : Set (ℝ × M)} (hK : Qp K) (hKJ : K ⊆ J ×ˢ univ) :
    ∃ δ > 0, ∀ z ∈ K, ∃ (V : Set M) (Φ : ℝ × M → M),
      IsOpen V ∧ z.2 ∈ V ∧ Ioo (z.1 - δ) (z.1 + δ) ⊆ J ∧
      Qd (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ Φ
        (Ioo (z.1 - δ) (z.1 + δ) ×ˢ V) ∧
      (∀ y ∈ V, Φ (z.1, y) = y) ∧
      (∀ y ∈ V, ∀ t ∈ Ioo (z.1 - δ) (z.1 + δ),
        HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 n) (fun r => Φ (r, y)) t
          ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (Φ (t, y))))) := by
  let P : (ℝ × M) → ℝ → Prop := fun z δ =>
    ∃ (V : Set M) (Φ : ℝ × M → M),
      IsOpen V ∧ z.2 ∈ V ∧ Ioo (z.1 - δ) (z.1 + δ) ⊆ J ∧
      Qd (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ Φ
        (Ioo (z.1 - δ) (z.1 + δ) ×ˢ V) ∧
      (∀ y ∈ V, Φ (z.1, y) = y) ∧
      (∀ y ∈ V, ∀ t ∈ Ioo (z.1 - δ) (z.1 + δ),
        HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 n) (fun r => Φ (r, y)) t
          ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (Φ (t, y)))))
  have hmono {z : ℝ × M} {δ ε : ℝ} (hδε : δ ≤ ε) : P z ε → P z δ := by
    rintro ⟨V, Φ, hV, hzV, hJ', hΦ, hi, adR⟩
    have hsub : Ioo (z.1 - δ) (z.1 + δ) ⊆ Ioo (z.1 - ε) (z.1 + ε) :=
      Ioo_subset_Ioo (by linarith) (by linarith)
    exact ⟨V, Φ, hV, hzV, hsub.trans hJ', hΦ.mono (prod_mono hsub subset_rfl),
      hi, fun y hy t ht => adR y hy t (hsub ht)⟩
  change ∃ δ > 0, ∀ z ∈ K, P z δ
  refine hK.induction_on (p := fun S => ∃ δ > 0, ∀ z ∈ S, P z δ) ?_ ?_ ?_ ?_
  · exact ⟨1, zero_lt_one, fun z hz => False.elim hz⟩
  · rintro S T hST ⟨δ, hδ, h⟩
    exact ⟨δ, hδ, fun z hz => h z (hST hz)⟩
  · rintro S T ⟨δ, hδ, hS⟩ ⟨ε, hε, hT⟩
    refine ⟨min δ ε, lt_min hδ hε, ?_⟩
    intro z hz
    rcases hz with hz | hz
    · exact hmono (min_le_left _ _) (hS z hz)
    · exact hmono (min_le_right _ _) (hT z hz)
  · rintro ⟨s, x⟩ hx
    obtain ⟨N, δ, hN, soG, hδ, hlocal⟩ :=
      soB hJ hX (hKJ hx).1 x
    exact ⟨N, mem_nhdsWithin_of_mem_nhds (hN.mem_nhds soG), δ, hδ, hlocal⟩
end Poincare.Manifold
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qb ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [Qm M] [Qq M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qv M]
  {K : oz n M} {tau : ℝ} {R : aUH K tau}
theorem bMQ.iCu
    {L : ccf n} {J : Set ℝ} {U : Set L.carrier.carrier}
    (e : bMQ (R := R) L (J ×ˢ U)) (hU : IsOpen U)
    (q : L.carrier.carrier) (p : ℝ × Qb ℝ (Fin n)) (ht : J ∈ 𝓝 p.1)
    (hp : p.2 ∈ (extChartAt (𝓡 n) q).target ∧ (extChartAt (𝓡 n) q).symm p.2 ∈ U) :
    ∀ᶠ y in 𝓝 p.2,
      let φ := fun z ↦ (e.toFun (p.1, (extChartAt (𝓡 n) q).symm z)).2
      Qn (𝓡 n) (𝓡 n) ∞ φ y ∧
      Function.Injective (mfderiv (𝓡 n) (𝓡 n) φ y) ∧
      ∀ a b : Fin n, (R.flow.metric p.1).c7 φ y
        (EuclideanSpace.basisFun (Fin n) ℝ a) (EuclideanSpace.basisFun (Fin n) ℝ b) =
          bUk e q a b (p.1, y) := by
  let c := extChartAt (𝓡 n) q
  let f : L.carrier.carrier → M := fun y ↦ (e.toFun (p.1, y)).2
  let W := c.target ∩ c.symm ⁻¹' U
  have hW : IsOpen W :=
    (contMDiffOn_extChartAt_symm (n := ∞) q).continuousOn.isOpen_inter_preimage
      (isOpen_extChartAt_target q) hU
  apply Filter.Eventually.mono (hW.mem_nhds hp)
  intro y hy
  have hc : Qn (𝓡 n) (𝓡 n) ∞ c.symm y :=
    (contMDiffWithinAt_extChartAt_symm_target (n := ∞) q hy.1).contMDiffAt
      (extChartAt_target_mem_nhds' hy.1)
  have hf : Qn (𝓡 n) (𝓡 n) ∞ f (c.symm y) :=
    e.dF2 hU ht hy.2
  have hd : mfderiv (𝓡 n) (𝓡 n) (f ∘ c.symm) y =
      (mfderiv (𝓡 n) (𝓡 n) f (c.symm y)).comp (mfderiv (𝓡 n) (𝓡 n) c.symm y) :=
    mfderiv_comp y (hf.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp))
  refine ⟨hf.comp y hc, ?_, ?_⟩
  · change Function.Injective (mfderiv (𝓡 n) (𝓡 n) (f ∘ c.symm) y)
    rw [hd]
    have hi : (mfderiv (𝓡 n) (𝓡 n) c.symm y).IsInvertible := by
      simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
        isInvertible_mfderivWithin_extChartAt_symm hy.1
    exact (e.mc8 hU ht hy.2).comp hi.injective
  · intro a b
    change (R.flow.metric p.1).inner (f (c.symm y))
      (mfderiv (𝓡 n) (𝓡 n) (f ∘ c.symm) y (EuclideanSpace.basisFun (Fin n) ℝ a))
      (mfderiv (𝓡 n) (𝓡 n) (f ∘ c.symm) y (EuclideanSpace.basisFun (Fin n) ℝ b)) = _
    rw [hd]
    rfl
namespace ahf
variable {S : afq K} (G : ahf S)
theorem iCv (q : G.limit.carrier.carrier)
    (p : ℝ × Qb ℝ (Fin n)) (ht : p.1 < 0)
    (hp : p.2 ∈ (extChartAt (𝓡 n) q).target) :
    Tendsto (fun z : ℕ × (ℝ × Qb ℝ (Fin n)) ↦
      ((S.rescaling (G.subsequence z.1)).flow.connection z.2.1).iQ
        ((G.embedding z.1).toFun (z.2.1, (extChartAt (𝓡 n) q).symm z.2.2)).2)
      (atTop ×ˢ 𝓝 p) (𝓝 ((G.limit.flow.connection p.1).iQ
        ((extChartAt (𝓡 n) q).symm p.2))) := by
  obtain ⟨g, D, V, hVo, hpV, _, heq⟩ := G.limit.carrier.bDa
    (G.limit.flow.metric p.1) q p.1 p.2 hp
  have hg := Filter.Eventually.mono (hVo.mem_nhds hpV) heq
  let φ := fun (z : ℕ × (ℝ × Qb ℝ (Fin n))) y ↦
    ((G.embedding z.1).toFun (z.2.1, (extChartAt (𝓡 n) q).symm y)).2
  have hφ := (G.eWN q p ht hp).mono fun z hz ↦
    (G.embedding z.1).iCu (G.ae9 z.1) q z.2 hz.1 hz.2
  have hj (r : ℕ) (_hr : r ≤ 2) (a b : Fin n) :
      Tendsto (fun z : ℕ × (ℝ × Qb ℝ (Fin n)) ↦ iteratedFDeriv ℝ r
        (fun y ↦ ((S.rescaling (G.subsequence z.1)).flow.metric z.2.1).c7
          (φ z) y (EuclideanSpace.basisFun (Fin n) ℝ a)
            (EuclideanSpace.basisFun (Fin n) ℝ b)) z.2.2)
        (atTop ×ˢ 𝓝 p) (𝓝 (iteratedFDeriv ℝ r (fun y ↦ g.inner y
          (EuclideanSpace.basisFun (Fin n) ℝ a) (EuclideanSpace.basisFun (Fin n) ℝ b)) p.2)) := by
    rw [G.limit.carrier.bXw
      q (fun _ x v w ↦ (G.limit.flow.metric p.1).inner x v w) p.1 p.2 g hg r a b]
    apply (G.gK5 q r a b p ht hp).congr'
    filter_upwards [hφ] with z hz
    have he : (fun y ↦ ((S.rescaling (G.subsequence z.1)).flow.metric z.2.1).c7
        (φ z) y (EuclideanSpace.basisFun (Fin n) ℝ a)
          (EuclideanSpace.basisFun (Fin n) ℝ b)) =ᶠ[𝓝 z.2.2]
        (fun y ↦ bUk (G.embedding z.1) q a b (z.2.1, y)) :=
      hz.mono (fun y hy ↦ hy.2.2 a b)
    exact (he.iteratedFDeriv ℝ r).self_of_nhds.symm
  have hn := aO.fYz
    (fun z : ℕ × (ℝ × Qb ℝ (Fin n)) ↦
      (S.rescaling (G.subsequence z.1)).flow.connection z.2.1) φ D
    (fun z ↦ z.2.2) p.2 (hφ.mono fun _ hz ↦ hz.mono fun _ hy ↦ ⟨hy.1, hy.2.1⟩) hj
  rw [G.limit.carrier.exA
    (G.limit.flow.metric p.1) (G.limit.flow.connection p.1) q p.1 p.2 hp g D hg] at hn
  exact hn
theorem gKW (p : ℝ × G.limit.carrier.carrier)
    (ht : p.1 < 0) :
    Tendsto (fun z : ℕ × (ℝ × G.limit.carrier.carrier) ↦
      ((S.rescaling (G.subsequence z.1)).flow.connection z.2.1).iQ
        ((G.embedding z.1).toFun z.2).2)
      (atTop ×ˢ 𝓝 p) (𝓝 ((G.limit.flow.connection p.1).iQ p.2)) := by
  let c := extChartAt (𝓡 n) p.2
  have hx : p.2 ∈ c.source := mem_extChartAt_source p.2
  have hc : ContinuousAt (fun z : ℝ × G.limit.carrier.carrier ↦ (z.1, c z.2)) p :=
    continuousAt_fst.prodMk ((continuousAt_extChartAt p.2).comp continuousAt_snd)
  have hn := (G.iCv p.2
    (p.1, c p.2) ht (c.map_source hx)).comp (tendsto_id.prodMap hc.tendsto)
  change Tendsto (fun z : ℕ × (ℝ × G.limit.carrier.carrier) ↦
      ((S.rescaling (G.subsequence z.1)).flow.connection z.2.1).iQ
        ((G.embedding z.1).toFun (z.2.1, c.symm (c z.2.2))).2)
      (atTop ×ˢ 𝓝 p) (𝓝 ((G.limit.flow.connection p.1).iQ (c.symm (c p.2)))) at hn
  rw [c.left_inv hx] at hn
  apply hn.congr'
  filter_upwards [tendsto_snd.eventually (continuousAt_snd.preimage_mem_nhds
    (extChartAt_source_mem_nhds (I := 𝓡 n) p.2))] with z hz
  rw [c.left_inv hz]
theorem p4Z (p : ℝ × G.limit.carrier.carrier)
    (ht : p.1 < 0) {B : ℝ} (hB : (G.limit.flow.connection p.1).iQ p.2 < B) :
    ∃ U ∈ 𝓝 p, ∀ᶠ k in atTop, ∀ z ∈ U,
      ((S.rescaling (G.subsequence k)).flow.connection z.1).iQ
        ((G.embedding k).toFun z).2 < B := by
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.mp
    ((G.gKW p ht).eventually (Iio_mem_nhds hB))
  exact ⟨{z | Q z}, hQ, hP.mono (fun k hk z hz ↦ hPQ hk hz)⟩
theorem iCw
    {A : Set (ℝ × G.limit.carrier.carrier)} (hA : Qp A)
    (ht : ∀ p ∈ A, p.1 < 0) {B : ℝ}
    (hB : ∀ p ∈ A, (G.limit.flow.connection p.1).iQ p.2 < B) :
    ∀ᶠ k in atTop, ∀ p ∈ A,
      ((S.rescaling (G.subsequence k)).flow.connection p.1).iQ
        ((G.embedding k).toFun p).2 < B := by
  classical
  choose U hU hb using fun p : A ↦
    G.p4Z p.val (ht p.val p.property) (hB p.val p.property)
  obtain ⟨s, hs⟩ := hA.elim_nhds_subcover' (fun p hp ↦ U ⟨p, hp⟩)
    (fun p hp ↦ hU ⟨p, hp⟩)
  filter_upwards [s.eventually_all.mpr (fun p _ ↦ hb p)] with k hk p hp
  obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.mp (hs hp)
  exact hk q hq p hpq
end ahf
end PoincareMT
end
section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal NNReal Topology BigOperators
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qb ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M] [Qm M] [Qq M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qv M]
private theorem lIL (g h : RiemannianMetric n M)
    (heq : ∀ x (v w : Qa (𝓡 n) x), g.inner x v w = h.inner x v w) :
    g = h := by
  have hi : g.inner = h.inner := by
    funext x
    exact ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ heq x v w
  cases g
  cases h
  cases hi
  rfl
namespace aUH
variable {K : oz n M} {tau : ℝ} (R : aUH K tau)
theorem jZR (t : ℝ) (ht : t < 0) :
    R.flow.metric t = ac3 (K.flow.metric (tau * t)) (1 / tau)
      (one_div_pos.mpr R.ai5) := by
  apply lIL
  intro x v w
  exact R.dVx t ht x v w
theorem complete (t : ℝ) (ht : t < 0) : mC (R.flow.metric t) := by
  rw [R.jZR t ht]
  exact cj3 _ _ _
    (K.complete (tau * t) (mul_nonpos_of_nonneg_of_nonpos R.ai5.le ht.le))
theorem lET (t : ℝ) (ht : t < 0) (x y : M) :
    (R.flow.metric t).edist x y =
      ENNReal.ofReal (Real.sqrt (1 / tau)) * (K.flow.metric (tau * t)).edist x y := by
  rw [R.jZR t ht, beT]
theorem p3K (t : ℝ) (ht : t < 0) (p : M) (r : ℝ) :
    (R.flow.metric t).ball p (Real.sqrt (1 / tau) * r) =
      (K.flow.metric (tau * t)).ball p r := by
  ext x
  change (R.flow.metric t).edist p x < ENNReal.ofReal (Real.sqrt (1 / tau) * r) ↔ _
  rw [R.lET t ht, ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  exact ENNReal.mul_lt_mul_iff_right
    (ENNReal.ofReal_ne_zero_iff.mpr (Real.sqrt_pos.mpr (one_div_pos.mpr R.ai5)))
    ENNReal.ofReal_ne_top
end aUH
private theorem yz9
    (g : RiemannianMetric n M) (c : ℝ) (hc : 0 < c) :
    m7 (ac3 g c hc) =
      ENNReal.ofReal (Real.sqrt c) ^ n • m7 g := by
  let : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qu (Qb ℝ (Fin n))
      (Qa (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  let m₁ : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  let H₁ := @Measure.hausdorffMeasure M m₁ inferInstance inferInstance (n : ℝ)
  let g' := ac3 g c hc
  let : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
    ⟨g'.toRiemannianMetric⟩
  let : Qu (Qb ℝ (Fin n))
      (Qa (𝓡 n) : M → Type _) :=
    ⟨⟨g'.inner, g'.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  let m₂ : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  let H₂ := @Measure.hausdorffMeasure M m₂ inferInstance inferInstance (n : ℝ)
  let C : ℝ≥0 := ⟨Real.sqrt c, Real.sqrt_nonneg c⟩
  have aLJ : (C : ℝ≥0∞) = ENNReal.ofReal (Real.sqrt c) :=
    ENNReal.ofReal_coe_nnreal.symm
  have aYC : C ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hc)
  have hne : (C : ℝ≥0∞) ≠ 0 := by
    rw [aLJ]
    exact (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr hc)).ne'
  have zO : @LipschitzWith M M m₁.toPseudoEMetricSpace m₂.toPseudoEMetricSpace C id := by
    intro x y
    change g'.edist x y ≤ (C : ℝ≥0∞) * g.edist x y
    rw [beT, ← aLJ]
  have fDA : @AntilipschitzWith M M m₁.toPseudoEMetricSpace m₂.toPseudoEMetricSpace C⁻¹ id := by
    intro x y
    change g.edist x y ≤ ((C⁻¹ : ℝ≥0) : ℝ≥0∞) * g'.edist x y
    rw [beT, ENNReal.coe_inv aYC, ← aLJ]
    rw [← mul_assoc, ENNReal.inv_mul_cancel hne ENNReal.coe_ne_top, one_mul]
  have hH : H₂ = (C : ℝ≥0∞) ^ n • H₁ := by
    ext s hs
    have hup : H₂ s ≤ (C : ℝ≥0∞) ^ n * H₁ s := by
      simpa only [Set.image_id, ENNReal.rpow_natCast] using
        (@LipschitzWith.hausdorffMeasure_image_le M M m₁ m₂
          inferInstance inferInstance inferInstance inferInstance (K := C) (f := id)
          zO (d := (n : ℝ)) (by positivity) s)
    have hlo : H₁ s ≤ ((C : ℝ≥0∞) ^ n)⁻¹ * H₂ s := by
      simpa only [Set.image_id, ENNReal.rpow_natCast,
        ENNReal.coe_inv aYC, ENNReal.inv_pow] using
        (@AntilipschitzWith.le_hausdorffMeasure_image M M m₁ m₂
          inferInstance inferInstance inferInstance inferInstance (K := C⁻¹) (f := id)
          (d := (n : ℝ)) fDA (by positivity) s)
    have hmul : (C : ℝ≥0∞) ^ n * H₁ s ≤
        (C : ℝ≥0∞) ^ n * (((C : ℝ≥0∞) ^ n)⁻¹ * H₂ s) := by
      gcongr
    rw [← mul_assoc, ENNReal.mul_inv_cancel (pow_ne_zero _ hne)
      (ENNReal.pow_ne_top ENNReal.coe_ne_top), one_mul] at hmul
    exact le_antisymm hup hmul
  change _ • H₂ = ENNReal.ofReal (Real.sqrt c) ^ n • (_ • H₁)
  rw [hH, aLJ, smul_comm]
namespace aUH
variable {K : oz n M} {tau : ℝ} (R : aUH K tau)
theorem p3M (t : ℝ) (ht : t < 0) (E : Set M) :
    m7 (R.flow.metric t) E =
      ENNReal.ofReal (Real.sqrt (1 / tau)) ^ n *
        m7 (K.flow.metric (tau * t)) E := by
  rw [R.jZR t ht, yz9,
    Measure.smul_apply, smul_eq_mul]
theorem asd (t : ℝ) (ht : t < 0) (p : M) (r : ℝ) (hr : 0 < r)
    (kq : ∀ s ∈ Ioc (t - r ^ 2) t, ∀ x ∈ (R.flow.metric t).ball p r,
      |(R.flow.connection s).iQ x| ≤ r⁻¹ ^ 2) :
    ENNReal.ofReal (K.kappa * r ^ n) ≤
      m7 (R.flow.metric t) ((R.flow.metric t).ball p r) := by
  let q := Real.sqrt (1 / tau)
  have hq : 0 < q := Real.sqrt_pos.mpr (one_div_pos.mpr R.ai5)
  have hq2 : q ^ 2 = 1 / tau := Real.sq_sqrt (one_div_pos.mpr R.ai5).le
  have hr' : 0 < r / q := div_pos hr hq
  have ht' : tau * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos R.ai5.le ht.le
  have hrad : (r / q) ^ 2 = tau * r ^ 2 := by
    rw [div_pow, hq2]
    field_simp
  have hball : (K.flow.metric (tau * t)).ball p (r / q) =
      (R.flow.metric t).ball p r := by
    simpa only [q, mul_div_cancel₀ r hq.ne'] using
      (R.p3K t ht p (r / q)).symm
  have bl8 : ∀ s ∈ Ioc (tau * t - (r / q) ^ 2) (tau * t),
      ∀ x ∈ (K.flow.metric (tau * t)).ball p (r / q),
        |(K.flow.connection s).iQ x| ≤ (r / q)⁻¹ ^ 2 := by
    intro s hs x hx
    have htime : s / tau ∈ Ioc (t - r ^ 2) t := by
      rw [hrad] at hs
      constructor
      · apply (lt_div_iff₀ R.ai5).mpr
        nlinarith [hs.1]
      · apply (div_le_iff₀ R.ai5).mpr
        nlinarith [hs.2]
    have h := kq (s / tau) htime x (hball ▸ hx)
    rw [R.jZA _ (lt_of_le_of_lt htime.2 ht),
      mul_div_cancel₀ _ R.ai5.ne', abs_mul, abs_of_pos R.ai5] at h
    have aao : (r / q)⁻¹ ^ 2 = r⁻¹ ^ 2 / tau := by
      rw [inv_div, div_pow, hq2]
      simp only [div_eq_mul_inv, inv_pow]
      ring
    rw [aao]
    exact (le_div_iff₀ R.ai5).mpr (by simpa only [mul_comm] using h)
  have hvol := K.asd (r / q) hr' (tau * t) ht' p (r / q) hr' le_rfl bl8
  have jg : q ^ n * (K.kappa * (r / q) ^ n) = K.kappa * r ^ n := by
    rw [div_pow]
    field_simp
  rw [R.p3M t ht, ← hball]
  calc
    ENNReal.ofReal (K.kappa * r ^ n) =
        ENNReal.ofReal q ^ n * ENNReal.ofReal (K.kappa * (r / q) ^ n) := by
      rw [← ENNReal.ofReal_pow hq.le, ← ENNReal.ofReal_mul (pow_nonneg hq.le n), jg]
    _ ≤ _ := by gcongr
theorem au2 (t : ℝ) (ht : t < 0) (x : M) :
    (R.flow.connection t).aaO x := by
  let g := K.flow.metric (tau * t)
  let D := K.flow.connection (tau * t)
  let c := 1 / tau
  have hc : 0 < c := one_div_pos.mpr R.ai5
  let D' := asA g D c hc
  have kq (a b v w : Qa (𝓡 n) x) :
      (R.flow.connection t).jW x a b v w =
        c * D.jW x a b v w := by
    calc
      _ = D'.jW x a b v w :=
        (R.flow.connection t).s5w D'
          (Filter.Eventually.of_forall (fun y u v ↦ R.dVx t ht y u v)) a b v w
      _ = _ := c7x g D c hc x a b v w
  intro A hA
  let b := (R.flow.metric t).orthonormalBasis x
  have hsource := D.e9l x
    (K.au2 (tau * t)
      (mul_nonpos_of_nonneg_of_nonpos R.ai5.le ht.le) x) b A hA
  have afR : (R.flow.connection t).bVG x A =
      c * ∑ i, ∑ j, ∑ k, ∑ l,
        A i j * A k l * D.jW x (b i) (b j) (b k) (b l) := by
    unfold aO.bVG
    simp only [kq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    dsimp only [b]
    ring
  rw [afR]
  exact mul_nonneg hc.le hsource
end aUH
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.bY
theorem yGo
    {n : ℕ} {ι : Type*} [Nonempty ι] {U : ι → Type*} {M : Type*}
    [∀ i, Qc (U i)] [Qc M]
    [∀ i, Qe (Qb ℝ (Fin n)) (U i)]
    [Qe (Qb ℝ (Fin n)) M]
    [∀ i, Qf (𝓡 n) ∞ (U i)] [Qf (𝓡 n) ∞ M]
    (F : bY n M (Iio 0)) (aGh : ∀ i, bY n (U i) (Iic 0))
    (q : ∀ i, U i → M)
    (hq : ∀ i, IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (q i))
    (hcover : ∀ y, ∃ i x, q i x = y)
    (hinterior : ∀ t : ℝ, t < 0 → ∀ i (x : U i) (a b : Qa (𝓡 n) x),
      ((aGh i).metric t).inner x a b = (F.metric t).inner (q i x)
        (mfderiv (𝓡 n) (𝓡 n) (q i) x a)
        (mfderiv (𝓡 n) (𝓡 n) (q i) x b)) :
    ∃ G : bY n M (Iic 0),
      (∀ t : ℝ, t < 0 → G.metric t = F.metric t) ∧
      ∀ t : ℝ, t ≤ 0 → ∀ i (x : U i) (a b : Qa (𝓡 n) x),
        ((aGh i).metric t).inner x a b = (G.metric t).inner (q i x)
          (mfderiv (𝓡 n) (𝓡 n) (q i) x a)
          (mfderiv (𝓡 n) (𝓡 n) (q i) x b) := by
  classical
  have hinv (t : ℝ) (ht : t ≤ 0) (i j : ι) (x : U i) (y : U j)
      (hxy : q i x = q j y)
      (a b : Qa (𝓡 n) x) (c d : Qa (𝓡 n) y)
      (ha : mfderiv (𝓡 n) (𝓡 n) (q i) x a = mfderiv (𝓡 n) (𝓡 n) (q j) y c)
      (hb : mfderiv (𝓡 n) (𝓡 n) (q i) x b = mfderiv (𝓡 n) (𝓡 n) (q j) y d) :
      ((aGh i).metric t).inner x a b = ((aGh j).metric t).inner y c d := by
    have aya : EqOn (fun s => ((aGh i).metric s).inner x a b)
        (fun s => ((aGh j).metric s).inner y c d) (Iio 0) := by
      intro s hs
      dsimp only
      rw [hinterior s hs, hinterior s hs]
      have zF : ((F.metric s).inner (q i x) : Qb ℝ (Fin n) →L[ℝ]
          Qb ℝ (Fin n) →L[ℝ] ℝ) = (F.metric s).inner (q j y) :=
        congrArg (fun z : M => show EuclideanSpace ℝ (Fin n) →L[ℝ]
          Qb ℝ (Fin n) →L[ℝ] ℝ from (F.metric s).inner z) hxy
      have hv : ((mfderiv (𝓡 n) (𝓡 n) (q i) x a,
          mfderiv (𝓡 n) (𝓡 n) (q i) x b) :
          Qb ℝ (Fin n) × Qb ℝ (Fin n)) =
          (mfderiv (𝓡 n) (𝓡 n) (q j) y c, mfderiv (𝓡 n) (𝓡 n) (q j) y d) :=
        Prod.ext ha hb
      exact congrArg₂ (fun (B : Qb ℝ (Fin n) →L[ℝ]
        Qb ℝ (Fin n) →L[ℝ] ℝ)
        (v : Qb ℝ (Fin n) × Qb ℝ (Fin n)) => B v.1 v.2) zF hv
    exact aya.of_subset_closure
      (fun s hs => ((aGh i).equation s hs x a b).continuousWithinAt)
      (fun s hs => ((aGh j).equation s hs y c d).continuousWithinAt)
      Iio_subset_Iic_self (by rw [closure_Iio]) ht
  have hex (t : ℝ) := Poincare.Gluing.eoe
    (fun i => (aGh i).metric (min t 0)) q hq hcover
      (hinv (min t 0) (min_le_right _ _))
  let g (t : ℝ) := Classical.choose (hex t)
  have hpres (t : ℝ) (ht : t ≤ 0) (i : ι) (x : U i)
      (a b : Qa (𝓡 n) x) :
      ((aGh i).metric t).inner x a b = (g t).inner (q i x)
        (mfderiv (𝓡 n) (𝓡 n) (q i) x a) (mfderiv (𝓡 n) (𝓡 n) (q i) x b) := by
    have h := (Classical.choose_spec (hex t)).1 i x a b
    change ((aGh i).metric (min t 0)).inner x a b = (g t).inner (q i x)
      (mfderiv (𝓡 n) (𝓡 n) (q i) x a) (mfderiv (𝓡 n) (𝓡 n) (q i) x b) at h
    rwa [min_eq_left ht] at h
  have heq (t : ℝ) (ht : t < 0) : g t = F.metric t := by
    symm
    apply (Classical.choose_spec (hex t)).2 (F.metric t)
    intro i x a b
    simpa only [min_eq_left ht.le] using hinterior t ht i x a b
  have hsmooth : RiemannianMetric.ahF g (Iic 0) :=
    Poincare.Gluing.gHz
      (fun i => (aGh i).metric) g (fun i => (aGh i).smooth) q hq hcover hpres
  obtain ⟨G, hG⟩ := gHA aGh g hsmooth
    0 (g 0).abj q hq hcover hpres
  refine ⟨G, ?_, ?_⟩
  · simpa only [hG] using heq
  · simpa only [hG] using hpres
end PoincareMT.bY
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.aUH
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qb ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [Qm M] [Qq M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qv M]
  {K : oz n M} {tau : ℝ} (R : aUH K tau)
  (W : bIN (I := bDx) K.flow tau⁻¹
    (inv_pos.mpr R.ai5) 0)
def aY7 : oz n M :=
  K.ch9 (inv_pos.mpr R.ai5) le_rfl W
theorem mb2 (t : ℝ) (ht : t < 0) :
    (R.aY7 W).flow.metric t = R.flow.metric t := by
  have hinner : ((R.aY7 W).flow.metric t).inner = (R.flow.metric t).inner := by
    funext x
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    rw [R.dVx t ht]
    change ((K.ch9 (inv_pos.mpr R.ai5) le_rfl W).flow.metric t).inner x v w = _
    rw [K.mcv]
    simp only [zero_add, div_inv_eq_mul, one_div, mul_comm t tau]
  generalize (R.aY7 W).flow.metric t = g₁ at hinner ⊢
  generalize R.flow.metric t = g₂ at hinner ⊢
  cases g₁
  cases g₂
  cases hinner
  rfl
theorem yyp (t : ℝ) (ht : t < 0) (x : M) :
    ((R.aY7 W).flow.connection t).aF x =
      (R.flow.connection t).aF x := by
  rw [R.dDt t ht]
  change ((K.ch9 (inv_pos.mpr R.ai5) le_rfl W).flow.connection t).aF x = _
  rw [K.jZO]
  rw [show 0 + t / tau⁻¹ = tau * t by simp [mul_comm], div_inv_eq_mul, mul_comm]
theorem yym (p : M) (r : ℝ)
    (kq : ∀ s ∈ Icc (-(r ^ 2)) 0, ∀ x ∈ (K.flow.metric 0).ball p r,
      |(K.flow.connection s).iQ x| ≤ r⁻¹ ^ 2) :
    ∀ s ∈ Icc (-((Real.sqrt tau⁻¹ * r) ^ 2)) 0,
      ∀ x ∈ ((R.aY7 W).flow.metric 0).ball p (Real.sqrt tau⁻¹ * r),
        |((R.aY7 W).flow.connection s).iQ x| ≤
          (Real.sqrt tau⁻¹ * r)⁻¹ ^ 2 := by
  apply K.yzM (inv_pos.mpr R.ai5) le_rfl W p r
  simpa only [zero_sub] using kq
theorem yys (p : M) (r κ : ℝ) :
    (ENNReal.ofReal (κ * (Real.sqrt tau⁻¹ * r) ^ n) ≤
      m7 ((R.aY7 W).flow.metric 0)
        (((R.aY7 W).flow.metric 0).ball p (Real.sqrt tau⁻¹ * r))) ↔
      ENNReal.ofReal (κ * r ^ n) ≤
        m7 (K.flow.metric 0) ((K.flow.metric 0).ball p r) :=
  K.p3G (inv_pos.mpr R.ai5) le_rfl W p r κ
theorem yzT {b : ℝ} (hb : 0 < b) (x y : M) :
    aat (R.aY7 W).flow 0 x y b =
      aat K.flow 0 x y (tau * b) := by
  apply yzQ R.ai5 ?_ ?_ hb
  · intro t p v w
    change ((K.ch9 (inv_pos.mpr R.ai5) le_rfl W).flow.metric t).inner p v w = _
    rw [K.mcv]
    rw [show 0 + t / tau⁻¹ = tau * t by simp [mul_comm]]
  · intro t p
    change ((K.ch9 (inv_pos.mpr R.ai5) le_rfl W).flow.connection t).aF p = _
    rw [K.jZO]
    rw [show 0 + t / tau⁻¹ = tau * t by simp [mul_comm], div_inv_eq_mul, mul_comm]
theorem yzU (x y : M) :
    aat (R.aY7 W).flow 0 x y 1 =
      aat K.flow 0 x y tau := by
  simpa only [mul_one] using R.yzT W zero_lt_one x y
end PoincareMT.aUH
namespace PoincareMT.afq
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qb ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [Qm M] [Qq M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qv M]
  {K : oz n M} (S : afq K) (k : ℕ)
  (W : bIN (I := bDx) K.flow (S.scale k)⁻¹
    (inv_pos.mpr (S.rescaling k).ai5) 0)
theorem yyo :
    aat ((S.rescaling k).aY7 W).flow 0 S.reference (S.base k) 1 ≤
      (n : ℝ) / 2 := by
  rw [(S.rescaling k).yzU]
  exact S.f0y k
theorem yyj {subseq : ℕ → ℕ}
    (hX9 : StrictMono subseq) (r : ℝ) :
    ∀ᶠ k in Filter.atTop, (Real.sqrt (S.scale (subseq k))⁻¹ * r) ^ 2 ≤ 2 := by
  have jg := (S.fkc.comp hX9.tendsto_atTop).eventually_ge_atTop (r ^ 2)
  filter_upwards [jg] with k hk
  change r ^ 2 ≤ S.scale (subseq k) at hk
  rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr (S.iO _).le), inv_mul_eq_div]
  apply (div_le_iff₀ (S.iO _)).mpr
  linarith [S.iO (subseq k)]
end PoincareMT.afq
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qb ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M] [Qm M] [Qq M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qv M]
private theorem yyc
    (K : oz n M) (G : bY n M (Iic 0))
    (Q b : ℝ) (hQ : 0 < Q) (hb : b ≤ 0)
    (atI : ∀ s : ℝ, aI5 (K.flow.metric (b + s / Q))
      (G.metric s) (Diffeomorph.refl (𝓡 n) M ∞) Q) :
    aBl G K.kappa := by
  intro r₀ hr₀ t ht p r hr cru kq
  have hq : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  have hr' : 0 < r / Real.sqrt Q := div_pos hr hq
  have ht' : b + t / Q ≤ 0 := add_nonpos hb (div_nonpos_of_nonpos_of_nonneg ht hQ.le)
  have hrad : (r / Real.sqrt Q) ^ 2 = r ^ 2 / Q := by
    rw [div_pow, Real.sq_sqrt hQ.le]
  have hball : (K.flow.metric (b + t / Q)).ball p (r / Real.sqrt Q) =
      (G.metric t).ball p r := by
    have h := (atI t).ceW p (r / Real.sqrt Q)
    simpa only [Diffeomorph.coe_refl, id_eq, image_id, mul_div_cancel₀ r hq.ne'] using h
  have hnorm : ∀ s : ℝ, ∀ x : M,
      (G.connection s).iQ x =
        (K.flow.connection (b + s / Q)).iQ x / Q := by
    intro s x
    simpa only [Diffeomorph.coe_refl, id_eq] using
      (atI s).bEU (K.flow.connection (b + s / Q)) (G.connection s) x
  have bl8 : ∀ s ∈ Ioc (b + t / Q - (r / Real.sqrt Q) ^ 2) (b + t / Q),
      ∀ x ∈ (K.flow.metric (b + t / Q)).ball p (r / Real.sqrt Q),
        |(K.flow.connection s).iQ x| ≤ (r / Real.sqrt Q)⁻¹ ^ 2 := by
    intro s hs x hx
    have htime : Q * (s - b) ∈ Ioc (t - r ^ 2) t := by
      rw [hrad] at hs
      constructor
      · have := mul_lt_mul_of_pos_left hs.1 hQ
        field_simp at this
        nlinarith
      · have := mul_le_mul_of_nonneg_left hs.2 hQ.le
        field_simp at this
        nlinarith
    have h := kq (Q * (s - b)) htime x (hball ▸ hx)
    have aI4 : b + Q * (s - b) / Q = s := by field_simp; ring
    rw [hnorm, aI4, abs_div, abs_of_pos hQ] at h
    have hbound := (div_le_iff₀ hQ).mp h
    have aao : r⁻¹ ^ 2 * Q = (r / Real.sqrt Q)⁻¹ ^ 2 := by
      rw [inv_div, div_pow, Real.sq_sqrt hQ.le]
      simp only [div_eq_mul_inv, inv_pow]
      ring
    exact aao ▸ hbound
  have hvol := K.asd (r / Real.sqrt Q) hr' (b + t / Q) ht' p
    (r / Real.sqrt Q) hr' le_rfl bl8
  have z9 : m7 (G.metric t) ((G.metric t).ball p r) =
      ENNReal.ofReal (Real.rpow Q ((n : ℝ) / 2)) *
        m7 (K.flow.metric (b + t / Q))
          ((K.flow.metric (b + t / Q)).ball p (r / Real.sqrt Q)) := by
    have h := (atI t).b4V
      ((K.flow.metric (b + t / Q)).ball p (r / Real.sqrt Q))
    simpa only [Diffeomorph.coe_refl, image_id, hball] using h
  have hpow : Real.rpow Q ((n : ℝ) / 2) = (Real.sqrt Q) ^ n := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hQ.le]
    congr 1
    ring
  have jg : Real.rpow Q ((n : ℝ) / 2) * (K.kappa * (r / Real.sqrt Q) ^ n) =
      K.kappa * r ^ n := by
    rw [hpow, div_pow]
    field_simp
  rw [z9]
  calc
    ENNReal.ofReal (K.kappa * r ^ n) =
        ENNReal.ofReal (Real.rpow Q ((n : ℝ) / 2)) *
          ENNReal.ofReal (K.kappa * (r / Real.sqrt Q) ^ n) := by
      have hcoeff : 0 ≤ Real.rpow Q ((n : ℝ) / 2) := Real.rpow_nonneg hQ.le _
      rw [← ENNReal.ofReal_mul hcoeff, jg]
    _ ≤ _ := by gcongr
noncomputable def yyb
    (acC : avd.{u} n)
    (K : oz n M) (p : M) (b : ℝ) (hb : b ≤ 0)
    (hscalar : 0 < (K.flow.connection b).aF p) :
    aFS K p b := by
  let Q := (K.flow.connection b).aF p
  have hQ : 0 < Q := hscalar
  let I : mO := ⟨Iic 0, ordConnected_Iic,
    ⟨-1, by norm_num, 0, by simp, by norm_num⟩⟩
  let R := Classical.choice (acC.a4h M I K.flow Q hQ b)
  have hsub : Iic 0 ⊆ (alD Q hQ b I).domain := by
    intro s hs
    rw [a4i]
    exact add_nonpos hb (div_nonpos_of_nonpos_of_nonneg hs hQ.le)
  let G := Poincare.Geometry.bY.ad8.asr R.flow hsub
    ordConnected_Iic (show (Iic (0 : ℝ)).Nontrivial from I.nontrivial)
  have atI : ∀ s : ℝ, aI5 (K.flow.metric (b + s / Q))
      (G.metric s) (Diffeomorph.refl (𝓡 n) M ∞) Q := R.ctA
  have htime : ∀ s : ℝ, s ≤ 0 → b + s / Q ≤ 0 :=
    fun s hs ↦ add_nonpos hb (div_nonpos_of_nonpos_of_nonneg hs hQ.le)
  have hnorm : ∀ s : ℝ, ∀ x : M,
      (G.connection s).iQ x =
        (K.flow.connection (b + s / Q)).iQ x / Q := by
    intro s x
    simpa only [Diffeomorph.coe_refl, id_eq] using
      (atI s).bEU (K.flow.connection (b + s / Q)) (G.connection s) x
  have gDK : ∀ s : ℝ, ∀ x : M,
      (G.connection s).aF x =
        (K.flow.connection (b + s / Q)).aF x / Q := by
    intro s x
    simpa only [Diffeomorph.coe_refl, id_eq] using
      (atI s).scalar_eq (K.flow.connection (b + s / Q)) (G.connection s) x
  let target : oz n M := {
    flow := G
    kappa := K.kappa
    aqS := K.aqS
    complete := fun s hs ↦ (atI s).fbh.mpr (K.complete _ (htime s hs))
    au2 := by
      intro s hs x
      simpa only [Diffeomorph.coe_refl, id_eq] using
        ((atI s).jkP (K.flow.connection (b + s / Q))
          (G.connection s) x).mpr (K.au2 _ (htime s hs) x)
    a72 := by
      intro s hs
      obtain ⟨C, hC, hbound⟩ := K.a72 _ (htime s hs)
      refine ⟨C / Q, div_nonneg hC hQ.le, fun x ↦ ?_⟩
      rw [hnorm, abs_div, abs_of_pos hQ]
      exact div_le_div_of_nonneg_right (hbound x) hQ.le
    a6N := by
      intro s hs
      obtain ⟨x, hx⟩ := K.a6N _ (htime s hs)
      exact ⟨x, by rw [hnorm]; exact div_ne_zero hx hQ.ne'⟩
    asd := yyc K G Q b hQ hb atI }
  exact {
    scale := Q
    baS := rfl
    iO := hQ
    target := target
    dTi := rfl
    ahN := R.ahN
    scalar_eq := fun s _ x ↦ gDK s x
    bEU := fun s _ x ↦ hnorm s x
    bk0 := by
      change (G.connection 0).aF p = 1
      rw [gDK, zero_div, add_zero]
      exact div_self hQ.ne' }
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qb ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M] [Qm M] [Qq M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qv M]
def lPl
    (K : oz n M) : Prop :=
  ∀ R : ℝ, 0 < R → Nonempty (dRc K.flow 0 R)
def lCa
    (K : oz n M) (reference : M) (tau : ℕ → ℝ) : Prop :=
  Nonempty (yEC K reference tau)
structure lPm (n : ℕ) : Prop where
  setup : ∀ (M : Type u) [Qc M]
    [Qe (Qb ℝ (Fin n)) M]
    [Qf (𝓡 n) ∞ M] [Qm M] [Qq M]
    [T2Space M] [T3Space M] [SecondCountableTopology M] [Qv M]
    (K : oz n M) (reference : M) (tau : ℕ → ℝ),
    (ai5 : ∀ k, 0 < tau k) →
    (gFZ : Filter.Tendsto tau Filter.atTop Filter.atTop) →
    lCa K reference tau
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
structure jQa (n : ℕ) : Type (u + 2) where
  structural : ∀ (M : Type u) [Qc M]
    [Qe (Qb ℝ (Fin n)) M]
    [Qf (𝓡 n) ∞ M] [Qm M] [Qq M]
    [T2Space M] [T3Space M] [SecondCountableTopology M] [Qv M],
    ∀ K : oz n M, mbX K
def p2X (n : ℕ) : Prop :=
  Nonempty (jQa.{u} n)
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Manifold ContDiff
namespace PoincareMT
theorem yxL (D : aO auC)
    (φ : aZ → ℝ) (hφ : Jb (𝓡 2) 𝓘(ℝ, ℝ) ∞ φ) :
    Integrable (D.laplacian φ) auC.e6 ∧
      (∫ p, D.laplacian φ p ∂auC.e6) = 0 := by
  have hi := D.c67 (contMDiff_const (c := (1 : ℝ))) hφ
    (HasCompactSupport.of_compactSpace _)
  have hg := D.ocx (contMDiff_const (c := (1 : ℝ))) hφ
    (HasCompactSupport.of_compactSpace _)
  have oR (p : aZ) : D.gradient (fun _ => (1 : ℝ)) p = 0 := by
    simp [aO.gradient, mvfderiv_const]
  simp only [one_mul] at hi hg
  refine ⟨hi, ?_⟩
  simpa only [oR, map_zero, zero_apply, integral_zero, neg_zero] using hg
end PoincareMT
end
section
open Filter Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M30
theorem yNf (F : uO.{u}) (b : F.alS)
    (t : ℝ) (ht : t ∈ (F.box b).interval) (y : (F.box b).carrier.carrier) :
    F.scalar ⟨t, (F.box b).forward t ht y⟩ =
      ((F.box b).flow.connection t).aF y := by
  exact (((F.box b).flow.connection t).av9
    (F.connection t) isOpen_univ ((F.box b).aa6 t ht).contMDiffOn
    (fun z _ v w => ((F.box b).amg t ht z v w).symm) (mem_univ y)).symm
namespace Cylinder
variable {F : uO.{u}} {C : l5.{u}}
  {origin scale : ℝ} {I : Set ℝ} {U : Set C.carrier}
noncomputable def dF8 (e : abI F C origin scale I U)
    (x : C.carrier) (s : ℝ) : ℝ := by
  classical
  exact if hs : s ∈ I then F.scalar (e.aaF s hs x) else 0
@[simp] theorem f04 (e : abI F C origin scale I U)
    (x : C.carrier) {s : ℝ} (hs : s ∈ I) :
    dF8 e x s = F.scalar (e.aaF s hs x) := by
  classical
  exact dif_pos hs
theorem p8a
    (e : abI F C origin scale I U)
    {s : ℝ} (hs : s ∈ I) (x : C.carrier) (hx : x ∈ U) :
    ∃ b : F.alS, ∃ y : (F.box b).carrier.carrier, ∃ δ : ℝ, 0 < δ ∧
      ∀ s' ∈ I, |s' - s| < δ →
        origin + s' / scale ∈ (F.box b).interval ∧
          dF8 e x s' =
            ((F.box b).flow.connection (origin + s' / scale)).aF y := by
  obtain ⟨b, y, δ, hδ, hlocal⟩ := e.aAZ s hs x hx
  refine ⟨b, y, δ, hδ, ?_⟩
  intro s' hs' iJ
  obtain ⟨hb, yI⟩ := hlocal s' hs' iJ
  refine ⟨hb, ?_⟩
  rw [f04 e x hs']
  change (F.connection (origin + s' / scale)).aF (e.forward s' hs' x) = _
  rw [yI]
  exact yNf F b (origin + s' / scale) hb y
theorem p8b
    (e : abI F C origin scale I U)
    (x : C.carrier) {s : ℝ} (hs : s ∈ I)
    (b : F.alS) (y : (F.box b).carrier.carrier)
    {δ : ℝ} (hδ : 0 < δ)
    (hlocal : ∀ s' ∈ I, |s' - s| < δ →
      origin + s' / scale ∈ (F.box b).interval ∧
        dF8 e x s' =
          ((F.box b).flow.connection (origin + s' / scale)).aF y)
    {d : ℝ}
    (hd : Qr (fun t => ((F.box b).flow.connection t).aF y)
      d (F.box b).interval (origin + s / scale)) :
    Qr (dF8 e x) (d / scale) I s := by
  let V := I ∩ Metric.ball s δ
  have hsV : s ∈ V := ⟨hs, Metric.mem_ball_self hδ⟩
  have iJ (s' : ℝ) (hs' : s' ∈ V) : |s' - s| < δ := by
    simpa only [Real.dist_eq] using Metric.mem_ball.mp hs'.2
  have lB : Qr (fun t : ℝ => origin + t / scale) (1 / scale) V s :=
    (((hasDerivAt_id s).div_const scale).const_add origin).hasDerivWithinAt
  have hmap : MapsTo (fun t : ℝ => origin + t / scale) V (F.box b).interval :=
    fun s' hs' => (hlocal s' hs'.1 (iJ s' hs')).1
  have hcomp : Qr
      (fun t => ((F.box b).flow.connection (origin + t / scale)).aF y)
      (d / scale) V s := by
    simpa only [Function.comp_def, mul_one_div] using hd.comp s lB hmap
  have hscalar := hcomp.congr_of_mem
    (fun s' hs' => (hlocal s' hs'.1 (iJ s' hs')).2) hsV
  exact hscalar.mono_of_mem_nhdsWithin (inter_mem_nhdsWithin I (Metric.ball_mem_nhds s hδ))
theorem yNg (hC : kD.{u})
    (e : abI F C origin scale I U)
    {s : ℝ} (hs : s ∈ I) (x : C.carrier) (hx : x ∈ U) :
    ∃ d : ℝ, Qr (dF8 e x) d I s := by
  obtain ⟨b, y, δ, hδ, hlocal⟩ := p8a e hs x hx
  have hb := (hlocal s hs (by simpa only [sub_self, abs_zero] using hδ)).1
  exact ⟨_, p8b e x hs b y hδ hlocal
    (hC.ay4 3 (F.box b).carrier.carrier (F.box b).interval
      (F.box b).flow (origin + s / scale) hb y)⟩
theorem mfV
    {S : aew.{u}} (hC : kD.{u})
    {epsilon aQJ kappa r₀ mu : ℝ}
    (H : bf6 S epsilon aQJ kappa r₀ mu)
    {k : ℕ}
    (e : abI (S.flow k) C (S.base k).1 scale I U)
    {s : ℝ} (hs : s ∈ I) (hs₀ : s ≤ 0) (x : C.carrier) (hx : x ∈ U) :
    ∃ d : ℝ, Qr (dF8 e x) d I s ∧
      (4 * S.scale k ≤ dF8 e x s →
        |d| ≤ H.awW / scale * dF8 e x s ^ 2) := by
  by_cases anG : 4 * S.scale k ≤ dF8 e x s
  · obtain ⟨b, y, δ, hδ, hlocal⟩ := p8a e hs x hx
    obtain ⟨hb, hscalar⟩ := hlocal s hs (by simpa only [sub_self, abs_zero] using hδ)
    have htime : (S.base k).1 + s / scale ≤ (S.base k).1 :=
      add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg hs₀ e.iO.le)
    obtain ⟨d, hd, hbound⟩ := H.dp1 k b _ hb htime y
      (anG.trans_eq hscalar)
    refine ⟨d / scale,
      p8b e x hs b y hδ hlocal hd, ?_⟩
    intro _
    rw [abs_div, abs_of_pos e.iO]
    calc
      |d| / scale ≤ (H.awW *
          (((S.flow k).box b).flow.connection ((S.base k).1 + s / scale)).aF y
            ^ 2) / scale := div_le_div_of_nonneg_right hbound e.iO.le
      _ = H.awW / scale * dF8 e x s ^ 2 := by
        rw [hscalar]
        ring
  · obtain ⟨d, hd⟩ := yNg hC e hs x hx
    exact ⟨d, hd, fun hg => (anG hg).elim⟩
end Cylinder
end PoincareMT.M30
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology
universe uI uU uM
namespace PoincareMT.M30
theorem p7T
    {n : ℕ} {ι : Type uI} [Nonempty ι]
    {U : ι → Type uU} {M : Type uM}
    [∀ i, Qc (U i)] [Qc M]
    [∀ i, Qe (Qb ℝ (Fin n)) (U i)]
    [Qe (Qb ℝ (Fin n)) M]
    [∀ i, Qf (𝓡 n) ∞ (U i)] [Qf (𝓡 n) ∞ M]
    {a b : ℝ} (hab : a < b)
    (F : bY n M (Ioo a b))
    (aGh : ∀ i, bY n (U i) (Icc a b))
    (q : ∀ i, U i → M)
    (hq : ∀ i, IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (q i))
    (hcover : ∀ y, ∃ i x, q i x = y)
    (hinterior : ∀ t ∈ Ioo a b, ∀ i (x : U i)
      (v w : Qa (𝓡 n) x),
      ((aGh i).metric t).inner x v w = (F.metric t).inner (q i x)
        (mfderiv (𝓡 n) (𝓡 n) (q i) x v)
        (mfderiv (𝓡 n) (𝓡 n) (q i) x w)) :
    ∃ G : bY n M (Icc a b),
      (∀ t ∈ Ioo a b, G.metric t = F.metric t) ∧
      ∀ t ∈ Icc a b, ∀ i (x : U i)
        (v w : Qa (𝓡 n) x),
        ((aGh i).metric t).inner x v w = (G.metric t).inner (q i x)
          (mfderiv (𝓡 n) (𝓡 n) (q i) x v)
          (mfderiv (𝓡 n) (𝓡 n) (q i) x w) := by
  classical
  have hinv (t : ℝ) (ht : t ∈ Icc a b) (i j : ι) (x : U i) (y : U j)
      (hxy : q i x = q j y)
      (v w : Qa (𝓡 n) x) (v' w' : Qa (𝓡 n) y)
      (hv : mfderiv (𝓡 n) (𝓡 n) (q i) x v = mfderiv (𝓡 n) (𝓡 n) (q j) y v')
      (hw : mfderiv (𝓡 n) (𝓡 n) (q i) x w = mfderiv (𝓡 n) (𝓡 n) (q j) y w') :
      ((aGh i).metric t).inner x v w = ((aGh j).metric t).inner y v' w' := by
    have aya : EqOn (fun s => ((aGh i).metric s).inner x v w)
        (fun s => ((aGh j).metric s).inner y v' w') (Ioo a b) := by
      intro s hs
      dsimp only
      rw [hinterior s hs, hinterior s hs]
      have zF : ((F.metric s).inner (q i x) : Qb ℝ (Fin n) →L[ℝ]
          Qb ℝ (Fin n) →L[ℝ] ℝ) = (F.metric s).inner (q j y) :=
        congrArg (fun z : M => show EuclideanSpace ℝ (Fin n) →L[ℝ]
          Qb ℝ (Fin n) →L[ℝ] ℝ from (F.metric s).inner z) hxy
      have hvec : ((mfderiv (𝓡 n) (𝓡 n) (q i) x v,
          mfderiv (𝓡 n) (𝓡 n) (q i) x w) :
          Qb ℝ (Fin n) × Qb ℝ (Fin n)) =
          (mfderiv (𝓡 n) (𝓡 n) (q j) y v', mfderiv (𝓡 n) (𝓡 n) (q j) y w') :=
        Prod.ext hv hw
      exact congrArg₂ (fun (B : Qb ℝ (Fin n) →L[ℝ]
        Qb ℝ (Fin n) →L[ℝ] ℝ)
        (z : Qb ℝ (Fin n) × Qb ℝ (Fin n)) => B z.1 z.2)
          zF hvec
    exact aya.of_subset_closure
      (fun s hs => ((aGh i).equation s hs x v w).continuousWithinAt)
      (fun s hs => ((aGh j).equation s hs y v' w').continuousWithinAt)
      Ioo_subset_Icc_self (by rw [closure_Ioo hab.ne]) ht
  let clamp (t : ℝ) := max a (min t b)
  have bqd (t : ℝ) : clamp t ∈ Icc a b :=
    ⟨le_max_left _ _, max_le hab.le (min_le_right _ _)⟩
  have p7U (t : ℝ) (ht : t ∈ Icc a b) : clamp t = t := by
    dsimp only [clamp]
    rw [min_eq_left ht.2, max_eq_right ht.1]
  have hex (t : ℝ) := Poincare.Gluing.eoe
    (fun i => (aGh i).metric (clamp t)) q hq hcover (hinv (clamp t) (bqd t))
  let g (t : ℝ) := Classical.choose (hex t)
  have hpres (t : ℝ) (ht : t ∈ Icc a b) (i : ι) (x : U i)
      (v w : Qa (𝓡 n) x) :
      ((aGh i).metric t).inner x v w = (g t).inner (q i x)
        (mfderiv (𝓡 n) (𝓡 n) (q i) x v) (mfderiv (𝓡 n) (𝓡 n) (q i) x w) := by
    have h := (Classical.choose_spec (hex t)).1 i x v w
    change ((aGh i).metric (clamp t)).inner x v w = (g t).inner (q i x)
      (mfderiv (𝓡 n) (𝓡 n) (q i) x v) (mfderiv (𝓡 n) (𝓡 n) (q i) x w) at h
    rwa [p7U t ht] at h
  have heq (t : ℝ) (ht : t ∈ Ioo a b) : g t = F.metric t := by
    symm
    apply (Classical.choose_spec (hex t)).2 (F.metric t)
    intro i x v w
    simpa only [p7U t (Ioo_subset_Icc_self ht)] using hinterior t ht i x v w
  have hsmooth : RiemannianMetric.ahF g (Icc a b) :=
    Poincare.Gluing.gHz
      (fun i => (aGh i).metric) g (fun i => (aGh i).smooth) q hq hcover hpres
  obtain ⟨G, hG⟩ := bY.gHA
    aGh g hsmooth a (g a).abj q hq hcover hpres
  refine ⟨G, ?_, ?_⟩
  · simpa only [hG] using heq
  · simpa only [hG] using hpres
end PoincareMT.M30
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe uI uU uM
namespace PoincareMT.M30
theorem p7M
    {n : ℕ} {ι : Type uI} [Nonempty ι] {U : ι → Type uU} {M : Type uM}
    [∀ i, Qc (U i)] [Qc M]
    [∀ i, Qe (Qb ℝ (Fin n)) (U i)]
    [Qe (Qb ℝ (Fin n)) M]
    [∀ i, Qf (𝓡 n) ∞ (U i)] [Qf (𝓡 n) ∞ M]
    {J : Set ℝ} (t₀ : ℝ) (ht₀ : t₀ ∈ J)
    (g₀ : RiemannianMetric n M) (h : ℕ → ℝ → RiemannianMetric n M)
    (aGh : ∀ i, bY n (U i) J)
    (q : ∀ i, U i → M)
    (hq : ∀ i, IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (q i))
    (hcover : ∀ y, ∃ i x, q i x = y)
    (abE : ∀ t ∈ J, ∀ i (x : U i) (v w : Qa (𝓡 n) x),
      Tendsto (fun k => (h k t).inner (q i x)
        (mfderiv (𝓡 n) (𝓡 n) (q i) x v)
        (mfderiv (𝓡 n) (𝓡 n) (q i) x w)) atTop
          (𝓝 (((aGh i).metric t).inner x v w)))
    (yP : ∀ i (x : U i) (v w : Qa (𝓡 n) x),
      ((aGh i).metric t₀).inner x v w = g₀.inner (q i x)
        (mfderiv (𝓡 n) (𝓡 n) (q i) x v)
        (mfderiv (𝓡 n) (𝓡 n) (q i) x w))
    (yZ : ∀ i t, t ∈ J → ∀ x : U i,
      ((aGh i).connection t).aaO x) :
    ∃ F : bY n M J, F.metric t₀ = g₀ ∧
      (∀ t ∈ J, ∀ i (x : U i) (v w : Qa (𝓡 n) x),
        ((aGh i).metric t).inner x v w = (F.metric t).inner (q i x)
          (mfderiv (𝓡 n) (𝓡 n) (q i) x v)
          (mfderiv (𝓡 n) (𝓡 n) (q i) x w)) ∧
      ∀ t ∈ J, ∀ x : M, (F.connection t).aaO x := by
  classical
  have hinv (t : ℝ) (ht : t ∈ J) (i j : ι) (x : U i) (y : U j)
      (hxy : q i x = q j y)
      (v w : Qa (𝓡 n) x) (v' w' : Qa (𝓡 n) y)
      (hv : mfderiv (𝓡 n) (𝓡 n) (q i) x v = mfderiv (𝓡 n) (𝓡 n) (q j) y v')
      (hw : mfderiv (𝓡 n) (𝓡 n) (q i) x w = mfderiv (𝓡 n) (𝓡 n) (q j) y w') :
      ((aGh i).metric t).inner x v w = ((aGh j).metric t).inner y v' w' := by
    have hseq : (fun k => (h k t).inner (q i x)
          (mfderiv (𝓡 n) (𝓡 n) (q i) x v)
          (mfderiv (𝓡 n) (𝓡 n) (q i) x w)) =
        (fun k => (h k t).inner (q j y)
          (mfderiv (𝓡 n) (𝓡 n) (q j) y v')
          (mfderiv (𝓡 n) (𝓡 n) (q j) y w')) := by
      funext k
      let B : M → Qb ℝ (Fin n) →L[ℝ]
          Qb ℝ (Fin n) →L[ℝ] ℝ := fun z => (h k t).inner z
      change B (q i x) _ _ = B (q j y) _ _
      rw [hv, hw, hxy]
    have hi := abE t ht i x v w
    rw [hseq] at hi
    exact tendsto_nhds_unique hi (abE t ht j y v' w')
  let gLu (t : ℝ) := if t ∈ J then t else t₀
  have aeG (t : ℝ) : gLu t ∈ J := by
    dsimp [gLu]
    split_ifs with ht
    · exact ht
    · exact ht₀
  have p7N (t : ℝ) (ht : t ∈ J) : gLu t = t :=
    if_pos ht
  have hex (t : ℝ) := Poincare.Gluing.eoe
    (fun i => (aGh i).metric (gLu t)) q hq hcover
    (hinv (gLu t) (aeG t))
  let g (t : ℝ) := Classical.choose (hex t)
  have hpres (t : ℝ) (ht : t ∈ J) (i : ι) (x : U i)
      (v w : Qa (𝓡 n) x) :
      ((aGh i).metric t).inner x v w = (g t).inner (q i x)
        (mfderiv (𝓡 n) (𝓡 n) (q i) x v)
        (mfderiv (𝓡 n) (𝓡 n) (q i) x w) := by
    have hp := (Classical.choose_spec (hex t)).1 i x v w
    change ((aGh i).metric (gLu t)).inner x v w = (g t).inner (q i x)
      (mfderiv (𝓡 n) (𝓡 n) (q i) x v)
      (mfderiv (𝓡 n) (𝓡 n) (q i) x w) at hp
    rwa [p7N t ht] at hp
  have hzero : g t₀ = g₀ := by
    symm
    apply (Classical.choose_spec (hex t₀)).2 g₀
    intro i x v w
    simpa only [p7N t₀ ht₀] using yP i x v w
  have hsmooth : RiemannianMetric.ahF g J :=
    Poincare.Gluing.gHz
      (fun i => (aGh i).metric) g (fun i => (aGh i).smooth) q hq hcover hpres
  obtain ⟨F, hF⟩ := bY.gHA
    aGh g hsmooth t₀ (g t₀).abj q hq hcover hpres
  have p7O : ∀ t ∈ J, ∀ i (x : U i) (v w : Qa (𝓡 n) x),
      ((aGh i).metric t).inner x v w = (F.metric t).inner (q i x)
        (mfderiv (𝓡 n) (𝓡 n) (q i) x v)
        (mfderiv (𝓡 n) (𝓡 n) (q i) x w) := by
    simpa only [hF] using hpres
  refine ⟨F, by simpa only [hF] using hzero, p7O, ?_⟩
  intro t ht z
  obtain ⟨i, x, rfl⟩ := hcover z
  exact (((aGh i).connection t).bOd
    (F.connection t) isOpen_univ (hq i).contMDiff.contMDiffOn
    (fun y _ v w => p7O t ht i y v w) (mem_univ x)).mp (yZ i t ht x)
end PoincareMT.M30
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
private theorem aNa.iCu
    {n : ℕ} {T' T : ℝ} {C D : d5 n}
    {F : anZ n T' T C} {G : anZ n T' T D} {U : Set C.carrier}
    (e : aNa F G (Ioo T' T ×ˢ U)) (hU : IsOpen U)
    (q : C.carrier) (p : ℝ × Qb ℝ (Fin n)) (ht : p.1 ∈ Ioo T' T)
    (hp : p.2 ∈ (extChartAt (𝓡 n) q).target ∧ (extChartAt (𝓡 n) q).symm p.2 ∈ U) :
    ∀ᶠ y in 𝓝 p.2,
      let φ := fun z ↦ (e.toFun (p.1, (extChartAt (𝓡 n) q).symm z)).2
      Qn (𝓡 n) (𝓡 n) ∞ φ y ∧
      Function.Injective (mfderiv (𝓡 n) (𝓡 n) φ y) ∧
      ∀ a b : Fin n, (G.flow.metric p.1).c7 φ y
        (EuclideanSpace.basisFun (Fin n) ℝ a) (EuclideanSpace.basisFun (Fin n) ℝ b) =
          C.ahT q (aL1 F G e) a b (p.1, y) := by
  let c := extChartAt (𝓡 n) q
  let f : C.carrier → D.carrier := fun y ↦ (e.toFun (p.1, y)).2
  let W := c.target ∩ c.symm ⁻¹' U
  have hW : IsOpen W :=
    (contMDiffOn_extChartAt_symm (n := ∞) q).continuousOn.isOpen_inter_preimage
      (isOpen_extChartAt_target q) hU
  apply Filter.Eventually.mono (hW.mem_nhds hp)
  intro y hy
  have hc : Qn (𝓡 n) (𝓡 n) ∞ c.symm y :=
    (contMDiffWithinAt_extChartAt_symm_target (n := ∞) q hy.1).contMDiffAt
      (extChartAt_target_mem_nhds' hy.1)
  have hf : Qn (𝓡 n) (𝓡 n) ∞ f (c.symm y) :=
    e.aVQ hU ht hy.2
  have hd : mfderiv (𝓡 n) (𝓡 n) (f ∘ c.symm) y =
      (mfderiv (𝓡 n) (𝓡 n) f (c.symm y)).comp (mfderiv (𝓡 n) (𝓡 n) c.symm y) :=
    mfderiv_comp y (hf.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp))
  refine ⟨hf.comp y hc, ?_, ?_⟩
  · change Function.Injective (mfderiv (𝓡 n) (𝓡 n) (f ∘ c.symm) y)
    rw [hd]
    have hi : (mfderiv (𝓡 n) (𝓡 n) c.symm y).IsInvertible := by
      simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
        isInvertible_mfderivWithin_extChartAt_symm hy.1
    exact (e.f0Z hU ht hy.2).comp hi.injective
  · intro a b
    change (G.flow.metric p.1).inner (f (c.symm y))
      (mfderiv (𝓡 n) (𝓡 n) (f ∘ c.symm) y (EuclideanSpace.basisFun (Fin n) ℝ a))
      (mfderiv (𝓡 n) (𝓡 n) (f ∘ c.symm) y (EuclideanSpace.basisFun (Fin n) ℝ b)) = _
    rw [hd]
    rfl
namespace adL
variable {n : ℕ} {T' T : ℝ} {S : auw n T' T}
  (G : adL S)
private theorem fpr (q : G.f9.carrier)
    (p : ℝ × Qb ℝ (Fin n)) (ht : p.1 ∈ Ioo T' T)
    (hp : p.2 ∈ (extChartAt (𝓡 n) q).target) :
    ∃ j, ∃ U : Set (ℝ × Qb ℝ (Fin n)), IsOpen U ∧ p ∈ U ∧
      ∀ z ∈ U, z.1 ∈ Ioo T' T ∧
        z.2 ∈ (extChartAt (𝓡 n) q).target ∧
        (extChartAt (𝓡 n) q).symm z.2 ∈ G.exhaustion j := by
  let c := extChartAt (𝓡 n) q
  obtain ⟨j, hj⟩ := G.aoZ (isCompact_singleton (x := c.symm p.2))
  have hc : ContinuousAt c.symm p.2 :=
    ((contMDiffWithinAt_extChartAt_symm_target (n := ∞) q hp).contMDiffAt
      (extChartAt_target_mem_nhds' hp)).continuousAt
  have hU : ∀ᶠ z : ℝ × Qb ℝ (Fin n) in 𝓝 p,
      z.1 ∈ Ioo T' T ∧ z.2 ∈ c.target ∧ c.symm z.2 ∈ G.exhaustion j :=
    inter_mem (continuousAt_fst.preimage_mem_nhds (isOpen_Ioo.mem_nhds ht))
      (inter_mem (continuousAt_snd.preimage_mem_nhds (extChartAt_target_mem_nhds' hp))
        ((hc.comp continuousAt_snd).preimage_mem_nhds
          ((G.ae9 j).mem_nhds (hj (mem_singleton _)))))
  obtain ⟨U, hUsub, hUo, hpU⟩ := mem_nhds_iff.mp hU
  exact ⟨j, U, hUo, hpU, hUsub⟩
private theorem eWN (q : G.f9.carrier)
    (p : ℝ × Qb ℝ (Fin n)) (ht : p.1 ∈ Ioo T' T)
    (hp : p.2 ∈ (extChartAt (𝓡 n) q).target) :
    ∀ᶠ z : ℕ × (ℝ × Qb ℝ (Fin n)) in atTop ×ˢ 𝓝 p,
      z.2.1 ∈ Ioo T' T ∧ z.2.2 ∈ (extChartAt (𝓡 n) q).target ∧
        (extChartAt (𝓡 n) q).symm z.2.2 ∈ G.exhaustion z.1 := by
  obtain ⟨j, U, hUo, hpU, hU⟩ := G.fpr q p ht hp
  filter_upwards [(eventually_ge_atTop j).prod_mk (hUo.mem_nhds hpU)] with z hz
  exact ⟨(hU z.2 hz.2).1, (hU z.2 hz.2).2.1,
    G.auQ hz.1 (hU z.2 hz.2).2.2⟩
private theorem iCy (q : G.f9.carrier) (r : ℕ)
    (a b : Fin n) (p : ℝ × Qb ℝ (Fin n)) (ht : p.1 ∈ Ioo T' T)
    (hp : p.2 ∈ (extChartAt (𝓡 n) q).target) :
    Tendsto (fun z : ℕ × (ℝ × Qb ℝ (Fin n)) ↦
      iteratedFDeriv ℝ r (G.f9.ahT q
        (aL1 G.m4 (S.flow (G.subsequence z.1)) (G.embedding z.1)) a b) z.2)
      (atTop ×ˢ 𝓝 p) (𝓝 (iteratedFDeriv ℝ r (G.f9.ahT q
        (fun t x v w ↦ (G.m4.flow.metric t).inner x v w) a b) p)) := by
  obtain ⟨j, U, hUo, hpU, hU⟩ := G.fpr q p ht hp
  obtain ⟨C, hC, hpC, hCU⟩ := exists_compact_between isCompact_singleton hUo
    (singleton_subset_iff.mpr hpU)
  have hCn : C ∈ 𝓝 p := mem_of_superset
    (isOpen_interior.mem_nhds (hpC (mem_singleton p))) interior_subset
  have hdom : C ⊆ {z | z.1 ∈ Ioo T' T ∧
      z.2 ∈ (extChartAt (𝓡 n) q).target ∧
      (extChartAt (𝓡 n) q).symm z.2 ∈ G.exhaustion j} := fun z hz ↦ hU z (hCU hz)
  have hunif : Qw
      (fun k ↦ iteratedFDeriv ℝ r (G.f9.ahT q
        (aL1 G.m4 (S.flow (G.subsequence k)) (G.embedding k)) a b))
      (iteratedFDeriv ℝ r (G.f9.ahT q
        (fun t x v w ↦ (G.m4.flow.metric t).inner x v w) a b)) atTop C := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    obtain ⟨N, _, hN⟩ := G.aWC q j r C hC hdom ε hε
    exact (eventually_ge_atTop N).mono (fun k hk z hz ↦ by
      simpa only [dist_eq_norm, norm_sub_rev, bUm, d5.aGK,
        anZ.w9] using hN k hk a b z hz)
  have f0J : Qw
      (fun z : ℕ × (ℝ × Qb ℝ (Fin n)) ↦
        iteratedFDeriv ℝ r (G.f9.ahT q
          (aL1 G.m4 (S.flow (G.subsequence z.1)) (G.embedding z.1)) a b))
      (iteratedFDeriv ℝ r (G.f9.ahT q
        (fun t x v w ↦ (G.m4.flow.metric t).inner x v w) a b)) (atTop ×ˢ 𝓝 p) C :=
    fun V hV ↦ tendsto_fst.eventually (hunif V hV)
  apply f0J.tendsto_comp
    ((G.m4.eyJ q a b p ht hp).continuousAt_iteratedFDeriv
      (by exact_mod_cast le_top : (r : ℕ∞ω) ≤ ∞)).continuousWithinAt
  rw [nhdsWithin_eq_nhds.mpr hCn]
  exact tendsto_snd
private theorem gK5 (q : G.f9.carrier) (r : ℕ)
    (a b : Fin n) (p : ℝ × Qb ℝ (Fin n)) (ht : p.1 ∈ Ioo T' T)
    (hp : p.2 ∈ (extChartAt (𝓡 n) q).target) :
    Tendsto (fun z : ℕ × (ℝ × Qb ℝ (Fin n)) ↦ iteratedFDeriv ℝ r
      (fun y ↦ G.f9.ahT q
        (aL1 G.m4 (S.flow (G.subsequence z.1)) (G.embedding z.1)) a b
          (z.2.1, y)) z.2.2)
      (atTop ×ˢ 𝓝 p) (𝓝 (iteratedFDeriv ℝ r (fun y ↦ G.f9.ahT q
        (fun t x v w ↦ (G.m4.flow.metric t).inner x v w) a b (p.1, y)) p.2)) := by
  let P := ContinuousMultilinearMap.compContinuousLinearMapL
    (𝕜 := ℝ) (F := ℝ) (fun _ : Fin r ↦
      ContinuousLinearMap.inr ℝ ℝ (Qb ℝ (Fin n)))
  have h := P.continuous.continuousAt.tendsto.comp
    (G.iCy q r a b p ht hp)
  have hlim : iteratedFDeriv ℝ r (fun y ↦ G.f9.ahT q
      (fun t x v w ↦ (G.m4.flow.metric t).inner x v w) a b (p.1, y)) p.2 =
      P (iteratedFDeriv ℝ r (G.f9.ahT q
        (fun t x v w ↦ (G.m4.flow.metric t).inner x v w) a b) p) := by
    ext v
    exact Poincare.Analysis.bPq _
      (G.m4.eyJ q a b p ht hp) r v
  rw [← hlim] at h
  apply h.congr'
  filter_upwards [G.eWN q p ht hp] with z hz
  ext v
  exact (Poincare.Analysis.bPq _
    ((G.embedding z.1).j0f (G.ae9 z.1)
      q a b z.2 hz.1 hz.2) r v).symm
private theorem iCv (q : G.f9.carrier)
    (p : ℝ × Qb ℝ (Fin n)) (ht : p.1 ∈ Ioo T' T)
    (hp : p.2 ∈ (extChartAt (𝓡 n) q).target) :
    Tendsto (fun z : ℕ × (ℝ × Qb ℝ (Fin n)) ↦
      ((S.flow (G.subsequence z.1)).flow.connection z.2.1).iQ
        ((G.embedding z.1).toFun (z.2.1, (extChartAt (𝓡 n) q).symm z.2.2)).2)
      (atTop ×ˢ 𝓝 p) (𝓝 ((G.m4.flow.connection p.1).iQ
        ((extChartAt (𝓡 n) q).symm p.2))) := by
  obtain ⟨g, D, V, hVo, hpV, _, heq⟩ := G.f9.bDa
    (G.m4.w9 p.1) q p.1 p.2 hp
  have hg := Filter.Eventually.mono (hVo.mem_nhds hpV) heq
  let φ := fun (z : ℕ × (ℝ × Qb ℝ (Fin n))) y ↦
    ((G.embedding z.1).toFun (z.2.1, (extChartAt (𝓡 n) q).symm y)).2
  have hφ := (G.eWN q p ht hp).mono fun z hz ↦
    (G.embedding z.1).iCu (G.ae9 z.1) q z.2 hz.1 hz.2
  have hj (r : ℕ) (_hr : r ≤ 2) (a b : Fin n) :
      Tendsto (fun z : ℕ × (ℝ × Qb ℝ (Fin n)) ↦ iteratedFDeriv ℝ r
        (fun y ↦ ((S.flow (G.subsequence z.1)).flow.metric z.2.1).c7
          (φ z) y (EuclideanSpace.basisFun (Fin n) ℝ a)
            (EuclideanSpace.basisFun (Fin n) ℝ b)) z.2.2)
        (atTop ×ˢ 𝓝 p) (𝓝 (iteratedFDeriv ℝ r (fun y ↦ g.inner y
          (EuclideanSpace.basisFun (Fin n) ℝ a) (EuclideanSpace.basisFun (Fin n) ℝ b)) p.2)) := by
    rw [G.f9.bXw
      q (fun _ x v w ↦ (G.m4.flow.metric p.1).inner x v w) p.1 p.2 g hg r a b]
    apply (G.gK5 q r a b p ht hp).congr'
    filter_upwards [hφ] with z hz
    have he : (fun y ↦ ((S.flow (G.subsequence z.1)).flow.metric z.2.1).c7
        (φ z) y (EuclideanSpace.basisFun (Fin n) ℝ a)
          (EuclideanSpace.basisFun (Fin n) ℝ b)) =ᶠ[𝓝 z.2.2]
        (fun y ↦ G.f9.ahT q
          (aL1 G.m4 (S.flow (G.subsequence z.1)) (G.embedding z.1))
            a b (z.2.1, y)) := hz.mono (fun y hy ↦ hy.2.2 a b)
    exact (he.iteratedFDeriv ℝ r).self_of_nhds.symm
  have hn := aO.fYz
    (fun z : ℕ × (ℝ × Qb ℝ (Fin n)) ↦
      (S.flow (G.subsequence z.1)).flow.connection z.2.1) φ D
    (fun z ↦ z.2.2) p.2 (hφ.mono fun _ hz ↦ hz.mono fun _ hy ↦ ⟨hy.1, hy.2.1⟩) hj
  rw [G.f9.exA
    (G.m4.w9 p.1) (G.m4.flow.connection p.1) q p.1 p.2 hp g D hg] at hn
  exact hn
theorem gKW (p : ℝ × G.f9.carrier)
    (ht : p.1 ∈ Ioo T' T) :
    Tendsto (fun z : ℕ × (ℝ × G.f9.carrier) ↦
      ((S.flow (G.subsequence z.1)).flow.connection z.2.1).iQ
        ((G.embedding z.1).toFun z.2).2)
      (atTop ×ˢ 𝓝 p) (𝓝 ((G.m4.flow.connection p.1).iQ p.2)) := by
  let c := extChartAt (𝓡 n) p.2
  have hx : p.2 ∈ c.source := mem_extChartAt_source p.2
  have hc : ContinuousAt (fun z : ℝ × G.f9.carrier ↦ (z.1, c z.2)) p :=
    continuousAt_fst.prodMk ((continuousAt_extChartAt p.2).comp continuousAt_snd)
  have hn := (G.iCv p.2
    (p.1, c p.2) ht (c.map_source hx)).comp (tendsto_id.prodMap hc.tendsto)
  change Tendsto (fun z : ℕ × (ℝ × G.f9.carrier) ↦
      ((S.flow (G.subsequence z.1)).flow.connection z.2.1).iQ
        ((G.embedding z.1).toFun (z.2.1, c.symm (c z.2.2))).2)
      (atTop ×ˢ 𝓝 p) (𝓝 ((G.m4.flow.connection p.1).iQ (c.symm (c p.2)))) at hn
  rw [c.left_inv hx] at hn
  apply hn.congr'
  filter_upwards [tendsto_snd.eventually (continuousAt_snd.preimage_mem_nhds
    (extChartAt_source_mem_nhds (I := 𝓡 n) p.2))] with z hz
  rw [c.left_inv hz]
private theorem p4Z (p : ℝ × G.f9.carrier)
    (ht : p.1 ∈ Ioo T' T) {B : ℝ}
    (hB : (G.m4.flow.connection p.1).iQ p.2 < B) :
    ∃ U ∈ 𝓝 p, ∀ᶠ k in atTop, ∀ z ∈ U,
      ((S.flow (G.subsequence k)).flow.connection z.1).iQ
        ((G.embedding k).toFun z).2 < B := by
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.mp
    ((G.gKW p ht).eventually (Iio_mem_nhds hB))
  exact ⟨{z | Q z}, hQ, hP.mono (fun k hk z hz ↦ hPQ hk hz)⟩
theorem iCw
    {A : Set (ℝ × G.f9.carrier)} (hA : Qp A)
    (ht : ∀ p ∈ A, p.1 ∈ Ioo T' T) {B : ℝ}
    (hB : ∀ p ∈ A, (G.m4.flow.connection p.1).iQ p.2 < B) :
    ∀ᶠ k in atTop, ∀ p ∈ A,
      ((S.flow (G.subsequence k)).flow.connection p.1).iQ
        ((G.embedding k).toFun p).2 < B := by
  classical
  choose U hU hb using fun p : A ↦
    G.p4Z p.val (ht p.val p.property) (hB p.val p.property)
  obtain ⟨s, hs⟩ := hA.elim_nhds_subcover' (fun p hp ↦ U ⟨p, hp⟩)
    (fun p hp ↦ hU ⟨p, hp⟩)
  filter_upwards [s.eventually_all.mpr (fun p _ ↦ hb p)] with k hk p hp
  obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.mp (hs hp)
  exact hk q hq p hpq
end adL
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace Poincare.bY.ad8
open PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qb ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {J : Set ℝ}
private noncomputable def lGL : Equiv.Perm (Fin 6) :=
  Equiv.ofBijective ![4, 2, 5, 0, 3, 1] (by decide)
private lemma wmh {ι : Type*} [Fintype ι]
    (r q B : ι → ι → ℝ) (s : ι → ι → ι → ι → ℝ) (G : ι → ι → ι → ℝ) :
    (∑ i, ∑ j, (2 * B i j * q i j + r i j * (2 * ∑ k, ∑ l, s i j k l) -
      2 * ∑ k, G k i j)) =
    2 * (∑ i, ∑ j, ∑ k, ∑ l, r i j * s i j k l) -
      2 * (∑ k, ∑ i, ∑ j, G k i j) + 2 * (∑ i, ∑ j, q i j * B i j) := by
  have hG : (∑ i, ∑ j, ∑ k, G k i j) = ∑ k, ∑ i, ∑ j, G k i j := by
    calc
      _ = ∑ i, ∑ k, ∑ j, G k i j := by
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  simp only [show ∀ i j, 2 * B i j * q i j = 2 * (q i j * B i j) by intros; ring,
    show ∀ i j, r i j * (2 * ∑ k, ∑ l, s i j k l) =
      2 * (∑ k, ∑ l, r i j * s i j k l) by
        intros; simp only [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _
        apply Finset.sum_congr rfl; intro l _; ring,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hG]
  ring
lemma wmi
    (hC : ai0.{u}) (F : bY n M J)
    {t : ℝ} (ht : t ∈ interior J) (x : M)
    (a b : Qa (𝓡 n) x) :
    let D := F.connection t
    let e := (F.metric t).orthonormalBasis x
    F.aIL (fun s y z =>
      ∑ i, ∑ j, (F.connection s).jW y (z 0)
        ((F.metric s).orthonormalBasis y i) (z 1) ((F.metric s).orthonormalBasis y j) *
        (F.connection s).e4 y ((F.metric s).orthonormalBasis y i)
          ((F.metric s).orthonormalBasis y j)) t x ![a, b] =
      2 * (∑ i, ∑ j, ∑ k, ∑ l,
        D.jW x a (e i) b (e j) *
          D.jW x (e i) (e k) (e j) (e l) * D.e4 x (e k) (e l)) -
      2 * (∑ k, ∑ i, ∑ j,
        D.j7 D.wX x ![e k, a, e i, b, e j] *
          D.j7 D.v9 x ![e k, e i, e j]) +
      2 * (∑ i, ∑ j, D.e4 x (e i) (e j) *
        (D.aua x (e i) a (e j) b - D.aua x (e i) a b (e j) +
          D.aua x (e i) (e j) a b - D.aua x (e i) b a (e j))) := by
  classical
  let D := F.connection t
  let e := (F.metric t).orthonormalBasis x
  let R : ℝ → r6 n M 4 := fun s => (F.connection s).wX
  let S : ℝ → r6 n M 2 := fun s => (F.connection s).v9
  let U : ℝ → r6 n M 6 := fun s y z =>
    tensorProduct (R s) (S s) y (z ∘ lGL)
  have hD (s : ℝ) := hC.acO n M (F.metric s) (F.connection s)
  have hR (y : M) (z : Fin 4 → Qa (𝓡 n) y) :
      Ql ℝ (fun s => R s y z) t :=
    ((hC.bSP n M J F t (interior_subset ht) y (z 0) (z 1) (z 2) (z 3)).hasDerivAt
      (mem_interior_iff_mem_nhds.mp ht)).differentiableAt
  have hS (y : M) (z : Fin 2 → Qa (𝓡 n) y) :
      Ql ℝ (fun s => S s y z) t :=
    ((hC.e4_evolution n M J F t (interior_subset ht) y (z 0) (z 1)).hasDerivAt
      (mem_interior_iff_mem_nhds.mp ht)).differentiableAt
  have hU (s : ℝ) : vX (U s) :=
    (bHX (hD s).1 (hD s).2.1).perm lGL
  have hUt (y : M) (z : Fin 6 → Qa (𝓡 n) y) :
      Qj (fun s => U s y z) (deriv (fun s => U s y z) t) t :=
    ((hR y _).mul (hS y _)).hasDerivAt
  have hVt (y : M) (z : Fin 4 → Qa (𝓡 n) y) :
      Qj (fun s => (F.metric s).ak7 (U s) y z)
        (deriv (fun s => (F.metric s).ak7 (U s) y z) t) t :=
    (F.dQH (W := fun s y z => deriv (fun r => U r y z) s)
      ht y hU (hUt y) z).differentiableAt.hasDerivAt
  have htrace : (fun s y z =>
      ∑ i, ∑ j, (F.connection s).jW y (z 0)
        ((F.metric s).orthonormalBasis y i) (z 1) ((F.metric s).orthonormalBasis y j) *
        (F.connection s).e4 y ((F.metric s).orthonormalBasis y i)
          ((F.metric s).orthonormalBasis y j)) =
      (fun s => (F.metric s).ak7 ((F.metric s).ak7 (U s))) := by
    rfl
  dsimp only
  rw [htrace, F.lGM hC ht
    (fun s => (hU s).ak7)
    (W := fun s y z => deriv (fun r => (F.metric r).ak7 (U r) y z) s) hVt]
  change (∑ i, F.aIL (fun s => (F.metric s).ak7 (U s))
    t x ![e i,e i,a,b]) = _
  simp_rw [F.wmj hC ht hU
    (W := fun s y z => deriv (fun r => U r y z) s) hUt]
  change (∑ i, ∑ j, F.aIL U t x ![e j,e j,e i,e i,a,b]) = _
  have alz (i j : Fin (Module.finrank ℝ (Qa (𝓡 n) x))) :
      F.aIL U t x ![e j,e j,e i,e i,a,b] =
        F.aIL R t x ![a,e i,b,e j] * S t x ![e i,e j] +
        R t x ![a,e i,b,e j] * F.aIL S t x ![e i,e j] -
        2 * ∑ k, D.j7 (R t) x ![e k,a,e i,b,e j] *
          D.j7 (S t) x ![e k,e i,e j] := by
    rw [F.phg]
    have hv : ![e j,e j,e i,e i,a,b] ∘ lGL =
        ![a,e i,b,e j,e i,e j] := by
      ext k; fin_cases k <;> rfl
    rw [hv]
    exact F.wmk (hD t).1 (hD t).2.1
      ((hD t).2.2.1 _ _ (hD t).1) ((hD t).2.2.1 _ _ (hD t).2.1) hR hS x _ _ _ _ _ _
  simp_rw [alz]
  dsimp only [R, S]
  simp_rw [F.oJH hC ht, F.lhL hC ht]
  dsimp only [R, S, aO.wX, aO.v9,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
  have hB (i j : Fin (Module.finrank ℝ (Qa (𝓡 n) x))) :
      D.aua x a (e i) b (e j) - D.aua x a (e i) (e j) b -
        D.aua x a (e j) (e i) b + D.aua x a b (e i) (e j) =
      D.aua x (e i) a (e j) b - D.aua x (e i) a b (e j) +
        D.aua x (e i) (e j) a b - D.aua x (e i) b a (e j) := by
    rw [D.oJD (hD t) x a (e i) b (e j),
      D.oJD (hD t) x a (e i) (e j) b,
      D.oJC x a (e j) (e i) b,
      D.oJC x a b (e i) (e j)]
    ring
  change (∑ i, ∑ j, (
    2 * (D.aua x a (e i) b (e j) - D.aua x a (e i) (e j) b -
      D.aua x a (e j) (e i) b + D.aua x a b (e i) (e j)) *
      D.e4 x (e i) (e j) +
    D.jW x a (e i) b (e j) *
      (2 * ∑ k, ∑ l, D.jW x (e i) (e k) (e j) (e l) * D.e4 x (e k) (e l)) -
    2 * ∑ k, D.j7 D.wX x ![e k,a,e i,b,e j] *
      D.j7 D.v9 x ![e k,e i,e j])) = _
  simp_rw [hB]
  convert wmh
    (fun i j => D.jW x a (e i) b (e j))
    (fun i j => D.e4 x (e i) (e j))
    (fun i j => D.aua x (e i) a (e j) b - D.aua x (e i) a b (e j) +
      D.aua x (e i) (e j) a b - D.aua x (e i) b a (e j))
    (fun i j k l => D.jW x (e i) (e k) (e j) (e l) * D.e4 x (e k) (e l))
    (fun k i j => D.j7 D.wX x ![e k,a,e i,b,e j] *
      D.j7 D.v9 x ![e k,e i,e j]) using 1
  simp only [D, e, mul_assoc]
end Poincare.bY.ad8
end
section
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qc M] [Qm M] [Qq M]
  [Qe (Qb ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] [T2Space M] [T3Space M]
  [SecondCountableTopology M]
  {N : aPs (M := M)}
theorem u0a
    (G : eOz N)
    (T : ℝ) (hT : T ∈ G.flow.vO)
    (hempty : IsEmpty (G.flow.slice T).carrier) :
    ∃ E : fM7 G.flow,
      E.bWV ≤ T ∧
        ∀ s ∈ G.flow.vO, s < E.bWV →
          Nonempty (G.flow.slice s).carrier := by
  classical
  have ljT : 0 ≤ T := G.flow.ao7 hT
  let bounded := (G.cRf (Set.Icc 0 T) isCompact_Icc).toFinset
  have gwW : ∀ s : ℝ, s ∈ bounded ↔
      s ∈ G.flow.lG ∧ 0 ≤ s ∧ s ≤ T := by
    intro s
    simp only [bounded, Set.Finite.mem_toFinset, Set.mem_inter_iff, Set.mem_Icc]
  let anchors := insert 0 bounded
  have hzero : 0 ∈ anchors := Finset.mem_insert_self _ _
  let S := anchors.max' ⟨0, hzero⟩
  have oL5 : S ∈ anchors := anchors.max'_mem _
  have oL6 : 0 ≤ S := anchors.le_max' 0 hzero
  have hST : S ≤ T := by
    rcases Finset.mem_insert.mp oL5 with bSS | hS
    · simpa only [bSS] using ljT
    · exact ((gwW S).mp hS).2.2
  have fM8 : S ∈ G.flow.vO := by
    rw [G.azJ]
    exact oL6
  have l7 : Disjoint G.flow.lG (Set.Ioc S T) := by
    apply Set.disjoint_left.mpr
    intro t ht ahM
    have u0b : t ∈ anchors := Finset.mem_insert_of_mem
      ((gwW t).mpr ⟨ht,
        G.flow.ao7 (G.flow.aiI ht), ahM.2⟩)
    exact (not_lt_of_ge (anchors.le_max' t u0b)) ahM.1
  have g82 : IsEmpty (G.flow.slice S).carrier := by
    rcases hST.eq_or_lt with kZP | oL7
    · simpa only [kZP] using hempty
    · have hdomain : Set.Icc S T ⊆ G.flow.vO := by
        intro t ht
        rw [G.azJ]
        exact oL6.trans ht.1
      let slab := G.flow.am3 S T oL7 hdomain l7
      exact ⟨fun x => hempty.false (slab.identify ⟨T, ⟨oL7.le, le_rfl⟩⟩ x)⟩
  have hSne : S ≠ 0 := by
    intro bSS
    have u0c : IsEmpty (G.flow.slice 0).carrier := by
      simpa only [bSS] using g82
    exact u0c.false (Classical.choice G.flow.daV)
  have oL8 : S ∈ G.flow.lG := by
    rcases Finset.mem_insert.mp oL5 with bSS | hS
    · exact (hSne bSS).elim
    · exact ((gwW S).mp hS).1
  let E : fM7 G.flow :=
    { bWV := S
      ljU := fM8
      ljV := g82
      ljW := oL8
      jzF := fun t ht hSt => G.jzF S t fM8 ht hSt g82 }
  refine ⟨E, hST, ?_⟩
  intro s hs hsS
  by_contra hnonempty
  have u0d : IsEmpty (G.flow.slice s).carrier := not_nonempty_iff.mp hnonempty
  exact G.oL9 s hs u0d S fM8 hsS oL8
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {M : Type u} [Qc M]
  [Qe lQ M] [Qf (𝓡 3) ∞ M]
structure jrJ (M : Type u) [Qc M]
    [Qe lQ M] [Qf (𝓡 3) ∞ M]
    {t₀ t₁ : ℝ} (P : bLt M t₀ t₁) where
  width : fNe (P.flow.metric t₀) P.family
  m64 : cln P.flow
structure jrK (M : Type u) [Qc M]
    [Qe lQ M] [Qf (𝓡 3) ∞ M]
    {t₀ t₁ : ℝ} (P : bLt M t₀ t₁)
    (H : jrJ M P) where
  deformation : ∀ zeta : ℝ, 0 < zeta →
    Nonempty (k13 M P zeta)
noncomputable def k17
    (ag7 : aVC.{u}) (aoN : aLi.{u})
    {t₀ t₁ : ℝ} (P : bLt M t₀ t₁) :
    jrJ M P := by
  letI : T2Space M := P.hausdorff
  letI : SecondCountableTopology M := P.eK6
  let A : cln P.flow :=
    Classical.choice (aoN.2.2.2 M t₀ t₁ P.flow P.compact)
  refine
    { width := ag7.family (P.flow.metric t₀) P.compact P.family P.cQd
      m64 := A }
def a1z
    (ag7 : aVC.{u}) (aoN : aLi.{u}) : Prop :=
  ∀ (M : Type u) [Qc M]
    [Qe lQ M] [Qf (𝓡 3) ∞ M]
    {t₀ t₁ : ℝ} (P : bLt M t₀ t₁),
    Nonempty (jrK M P (k17 ag7 aoN P))
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
noncomputable def lj7
    {A : l5.{u}}
    (C : aAY A) :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ C.inclusion := by
  apply Poincare.cd8
    C.aBh
  intro x
  let f := C.inclusion
  let g := C.inverse
  have hfr : Qn (𝓡 3) (𝓡 3) ∞ f x := C.aBh.contMDiffAt
  have hgr : Qn (𝓡 3) (𝓡 3) ∞ g (f x) := by
    apply C.yF.contMDiffAt
    exact C.bSV.isOpen_range.mem_nhds ⟨x, rfl⟩
  have hcomp := mfderiv_comp x
    (hgr.mdifferentiableAt (by simp))
    (hfr.mdifferentiableAt (by simp))
  have hleft : g ∘ f = id := by
    funext y
    exact C.tA y
  have hcomp' :
      (mfderiv (𝓡 3) (𝓡 3) g (f x)).comp
          (mfderiv (𝓡 3) (𝓡 3) f x) =
        ContinuousLinearMap.id ℝ _ := by
    rw [← hcomp, hleft, mfderiv_id]
  have hinj : Function.Injective
      (mfderiv (𝓡 3) (𝓡 3) f x) := by
    intro v w hvw
    have hv := congrArg (fun L => L v) hcomp'
    have hw := congrArg (fun L => L w) hcomp'
    change (mfderiv (𝓡 3) (𝓡 3) g (f x))
      ((mfderiv (𝓡 3) (𝓡 3) f x) v) = v at hv
    change (mfderiv (𝓡 3) (𝓡 3) g (f x))
      ((mfderiv (𝓡 3) (𝓡 3) f x) w) = w at hw
    exact hv.symm.trans ((congrArg _ hvw).trans hw)
  have hright : ∀ᶠ y in 𝓝 (f x), f (g y) = y := by
    filter_upwards [C.bSV.isOpen_range.mem_nhds ⟨x, rfl⟩] with y hy
    obtain ⟨z, rfl⟩ := hy
    exact congrArg f (C.tA z)
  have hcomp2 := mfderiv_comp (f := g) (g := f) (f x)
    (C.tA x ▸ hfr.mdifferentiableAt (by simp))
    (hgr.mdifferentiableAt (by simp))
  have oMW := hcomp2
  rw [show g (f x) = x from C.tA x] at oMW
  have u13 : (f ∘ g) =ᶠ[𝓝 (f x)] id := by
    filter_upwards [hright] with y hy
    exact hy
  have u14 :
      (mfderiv (𝓡 3) (𝓡 3) f x).comp
          (mfderiv (𝓡 3) (𝓡 3) g (f x)) =
        ContinuousLinearMap.id ℝ _ := by
    rw [← oMW, u13.mfderiv_eq, mfderiv_id]
  have hsurj : Function.Surjective
      (mfderiv (𝓡 3) (𝓡 3) f x) := by
    intro y
    refine ⟨(mfderiv (𝓡 3) (𝓡 3) g (f x)) y, ?_⟩
    exact congrArg (fun L => L y) u14
  exact ⟨by simpa [f] using hinj, by simpa [f] using hsurj⟩
noncomputable def jz9
    {A : l5.{u}}
    {J : Set ℝ}
    (C : aAY A)
    (F : bY 3 A.carrier J) :
    bY 3 C.carrier.carrier J :=
  F.caM C.inclusion
    (lj7 C)
    (fun t => RiemannianMetric.abj
      ((F.metric t).atF C.inclusion
        (lj7 C)))
@[simp] theorem ae10
    {A : l5.{u}}
    {J : Set ℝ}
    (C : aAY A)
    (F : bY 3 A.carrier J) (t : ℝ) (x : C.carrier.carrier)
    (v w : Qa (𝓡 3) x) :
    ((jz9 C F).metric t).inner x v w =
      (F.metric t).inner (C.inclusion x)
        (mfderiv (𝓡 3) (𝓡 3) C.inclusion x v)
        (mfderiv (𝓡 3) (𝓡 3) C.inclusion x w) := rfl
@[simp] theorem u1T
    {A : l5.{u}}
    {J : Set ℝ}
    (C : aAY A)
    (F : bY 3 A.carrier J) (t : ℝ) (x : C.carrier.carrier) :
    ((jz9 C F).connection t).aF x =
      (F.connection t).aF (C.inclusion x) := by
  apply ((jz9 C F).connection t).av9
    (F.connection t) isOpen_univ C.aBh.contMDiffOn
    (fun _ _ _ _ => rfl) (Set.mem_univ x)
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle Topology unitInterval
universe u
namespace PoincareMT
variable {M : Type u} [Qc M]
  [Qe lQ M] [Qf (𝓡 3) ∞ M]
theorem lko
    (q : aGf) (x : M) (Gamma : beX (M := M))
    (h : bvG q x Gamma) :
    boF Gamma q.pole = aky x := by
  let z : Fin 2 → I := fun _ => 0
  have hz : z ∈ Cube.boundary (Fin 2) := ⟨0, Or.inl rfl⟩
  have heq := Gamma.bCG.esE z
  rw [h.2, q.cf7 z hz] at heq
  exact heq.symm.trans ((Gamma.bCG.d7K z hz).trans
    (congrArg aky h.1))
theorem oNo
    (q : aGf) (x : M) (Gamma : beX (M := M))
    (h : bvG q x Gamma)
    (alpha : HomotopyGroup.Pi 2 (yW (M := M)) (aky x))
    (ha : bCF Gamma = ⟨x, alpha⟩) :
    Quotient.mk' (icW q (boF Gamma) (aky x)
      (lko q x Gamma h)) = alpha := by
  have hx := h.1
  subst x
  have aal : Gamma.cYb = alpha :=
    eq_of_heq (Sigma.mk.inj_iff.mp ha).2
  rw [← aal, Gamma.bCG.class_eq]
  apply congrArg Quotient.mk'
  apply GenLoop.ext
  intro z
  change Gamma.family (q.map z) = Gamma.bCG.daX z
  rw [Gamma.bCG.esE, h.2]
theorem u3B
    (B : aGH.{u}) (q : aGf)
    (x y : M) (C : dQX q y)
    (alpha : HomotopyGroup.Pi 2 (yW (M := M)) (aky x))
    (p : Path (aky x) (aky y))
    (F : C(abk, yW (M := M)))
    (hF : bLY q x alpha F) :
    bLY q y (bfF.map (B.transport 2) p alpha) F := by
  obtain ⟨Gamma, ahj, ha, eOD⟩ := hF
  obtain ⟨G, hG, hhom, alR⟩ := u3C B q
    (boF Gamma) (lko q x Gamma ahj) p
  rw [oNo q x Gamma ahj alpha ha] at alR
  obtain ⟨Delta, aOs, oNp⟩ := C.gw5
    (bfF.map (B.transport 2) p alpha)
  refine ⟨Delta, aOs, oNp, eOD.trans (hhom.trans ?_)⟩
  apply u3D q G (boF Delta)
    (aky y) hG (lko q y Delta aOs)
  exact alR.symm.trans
    (oNo q y Delta aOs _ oNp).symm
theorem u3E
    (S : aPQ.{u})
    {N : Type u} [Qc N]
    [Qe lQ N] [Qf (𝓡 3) ∞ N]
    (f : C(M, N)) (hsmooth : Jb (𝓡 3) (𝓡 3) ∞ f)
    (L : bto f) (x : M)
    (alpha : HomotopyGroup.Pi 2 (yW (M := M)) (aky x))
    (F : C(abk, yW (M := M)))
    (hF : bLY S.quotient x alpha F) :
    bLY S.quotient (f x)
      (aBg L.map (L.caT (rfl : f x = f x)) alpha)
      (L.map.comp F) := by
  obtain ⟨Gamma, ahj, ha, eOD⟩ := hF
  have hx := ahj.1
  subst x
  have aal : Gamma.cYb = alpha :=
    eq_of_heq (Sigma.mk.inj_iff.mp ha).2
  subst alpha
  obtain ⟨Delta, acg, apA, alR⟩ :=
    S.oMH f hsmooth L Gamma
  have hbase : Delta.basepoint = f Gamma.basepoint := congrArg Sigma.fst alR
  have hmap : boF Delta = L.map.comp (boF Gamma) := by
    ext c
    exact acg c
  refine ⟨Delta, ⟨hbase, apA.trans ahj.2⟩, alR, ?_⟩
  rw [hmap]
  exact (ContinuousMap.Homotopic.refl L.map).comp eOD
theorem jAb
    (S : aPQ.{u}) (B : aGH.{u})
    {N : Type u} [Qc N]
    [Qe lQ N] [Qf (𝓡 3) ∞ N]
    (f : C(M, N)) (hsmooth : Jb (𝓡 3) (𝓡 3) ∞ f)
    (L : bto f) (x : M) (y : N)
    (C : dQX S.quotient y)
    (alpha : HomotopyGroup.Pi 2 (yW (M := M)) (aky x))
    (p : Path (aky (f x)) (aky y))
    (F : C(abk, yW (M := M)))
    (hF : bLY S.quotient x alpha F) :
    bLY S.quotient y
      (bfF.map (B.transport 2) p
        (aBg L.map (L.caT (rfl : f x = f x)) alpha))
      (L.map.comp F) :=
  u3B B S.quotient (f x) y C _ p _
    (u3E S f hsmooth L x alpha F hF)
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I K : mO} {F : ald n X time I}
  {S : ∀ s : ℝ, aFQ F s}
  {T : ayA K} {C : Type v} [Qc C]
  [Qe (Qb ℝ (Fin n)) C] [Qf (𝓡 n) ∞ C]
  {e : aFv F T C}
structure u4q
    (D : arj F S)
    (G : aX3 e)
    (c : a82 G.metric) : Prop where
  dNA : ∀ (t : T.Point) (x : C)
      (u v w z : Qa (𝓡 n) x),
    (c t.val).jW x u v w z =
      byg D (e.tol9 (t, x))
        (G.abS t x u) (G.abS t x v)
        (G.abS t x w) (G.abS t x z)
  b86 : ∀ (t : T.Point) (x : C)
      (u v : Qa (𝓡 n) x),
    (c t.val).e4 x u v = arB D (e.tol9 (t, x))
      (G.abS t x u) (G.abS t x v)
  scalar_eq : ∀ (t : T.Point) (x : C),
    (c t.val).aF x =
      afA D (e.tol9 (t, x))
  bEU : ∀ (t : T.Point) (x : C),
    (c t.val).iQ x =
      bfH D (e.tol9 (t, x))
private theorem gxj
    (e : aFv F T C)
    (G : aX3 e)
    (t : T.Point) (x : C) (u : Qa (𝓡 n) x) :
    ((S t.val).aoE (aFR e S t x)).symm
        (G.abS t x u) =
      mfderiv (𝓡 n) (𝓡 n) (aFR e S t) x u := by
  rw [← eOL e S G t x u]
  exact (S t.val).aoE (aFR e S t x)
    |>.symm_apply_apply _
theorem jAv
    (D : arj F S)
    (e : aFv F T C)
    (G : aX3 e)
    (c : a82 G.metric) :
    u4q D G c := by
  have d7 (t : T.Point) : ∀ y ∈ (Set.univ : Set C),
      ∀ a b : Qa (𝓡 n) y,
      (G.metric t.val).inner y a b =
        (S t.val).abN.inner (aFR e S t y)
          (mfderiv (𝓡 n) (𝓡 n) (aFR e S t) y a)
          (mfderiv (𝓡 n) (𝓡 n) (aFR e S t) y b) := by
    intro y _ a b
    exact ((lkx (S := S) e G).dnl t y a b).symm
  refine { dNA := ?_, b86 := ?_, scalar_eq := ?_, bEU := ?_ }
  · intro t x u v w z
    have hlocal := dnm e S G t
    have h := (c t.val).bdj (D.at1 t.val)
      isOpen_univ hlocal.contMDiff.contMDiffOn (d7 t) (mem_univ x) u v w z
    rw [← gxj e G t x u,
      ← gxj e G t x v,
      ← gxj e G t x w,
      ← gxj e G t x z] at h
    rw [u4r D _ (e.asE (t, x))]
    exact h
  · intro t x u v
    have hlocal := dnm e S G t
    have h := (c t.val).bgB (D.at1 t.val)
      isOpen_univ hlocal.contMDiff.contMDiffOn (d7 t) (mem_univ x) u v
    rw [← gxj e G t x u,
      ← gxj e G t x v] at h
    rw [u4s D _ (e.asE (t, x))]
    exact h
  · intro t x
    have hlocal := dnm e S G t
    have h := (c t.val).av9
      (D.at1 t.val) isOpen_univ hlocal.contMDiff.contMDiffOn
      (d7 t) (mem_univ x)
    rw [ic4 D _ (e.asE (t, x))]
    exact h
  · intro t x
    have hlocal := dnm e S G t
    have h := (c t.val).bj7
      (D.at1 t.val) isOpen_univ hlocal.contMDiff.contMDiffOn
      (d7 t) (mem_univ x)
    rw [u4t D _ (e.asE (t, x))]
    exact h
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.Generalized.asS
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T r : ℝ} {x : (G.slices T).Point} {K : mO}
  {C : Type u} [Qc C]
  [Qe (Qb ℝ (Fin n)) C] [Qf (𝓡 n) ∞ C]
  [T2Space C] [SecondCountableTopology C]
theorem idg
    (j5 : aaM.{u} n)
    (B : byh G T x r K C) :
    ∃ F : bY n C K.domain, F.metric = B.metric.metric ∧
      (∀ (t : (G.oZ.interval K).Point) (c : C),
        (F.connection t.val).iQ c =
          bfH G.wC (B.embedding.tol9 (t, c))) ∧
      (∀ (t : (G.oZ.interval K).Point) (c : C),
        (F.connection t.val).aF c =
          afA G.wC (B.embedding.tol9 (t, c))) := by
  have H := j5.gauges X time I G.e9 G.slices G.oZ
    G.jN G.wC
  obtain ⟨c⟩ := H.ic2 C K B.embedding.toaFv
    B.metric.toaX3
  have heq : esN G.wC
      (Set.range B.embedding.tol9) := fun p _ u v => G.d7S p u v
  have cf9 := (H.jAy C K B.embedding B.metric c).mp heq
  let F : bY n C K.domain :=
    { metric := B.metric.metric
      connection := c
      interval := K.ordConnected
      nontrivial := K.nontrivial
      smooth := B.metric.smooth
      equation := cf9 }
  have aJ9 := H.fge C K B.embedding.toaFv
    B.metric.toaX3 c
  exact ⟨F, rfl, aJ9.bEU, aJ9.scalar_eq⟩
theorem lkN
    (B : byh G T x r K C) :
    aFR B.embedding.toaFv G.slices
      ⟨T, B.aKG⟩ = B.aSP := by
  funext c
  exact Subtype.ext (B.based c)
theorem oOe
    (j5 : aaM.{u} n)
    (B : byh G T x r K C)
    (c : C) (u v : Qa (𝓡 n) c) :
    (G.slices T).abN.inner (B.aSP c)
      (mfderiv (𝓡 n) (𝓡 n) B.aSP c u)
      (mfderiv (𝓡 n) (𝓡 n) B.aSP c v) =
        (B.metric.metric T).inner c u v := by
  have H := j5.gauges X time I G.e9 G.slices G.oZ
    G.jN G.wC
  obtain ⟨D⟩ := H.ic2 C K B.embedding.toaFv
    B.metric.toaX3
  have aJ9 := H.fge C K B.embedding.toaFv
    B.metric.toaX3 D
  have h := aJ9.dnl ⟨T, B.aKG⟩ c u v
  rw [lkN B] at h
  exact h
end PoincareMT.Generalized.asS
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ : ℝ} {x : G.Point} {E : acB G T x}
  {H : alT G T τ x E}
theorem vKE (D : cmE G T τ x E H) :
    Qg D.jacobian H.carrier := by
  let : T2Space (G.Horizontal x) :=
    FiberBundle.t2Space (Qb ℝ (Fin n)) G.Horizontal x
  let C := D.bcm.bTr
  let e := dSi H D.bcm
  let ρ := M10.asc (G.slices (T - τ)).abN e
  have he : Qd (𝓡 n) (𝓡 n) 1 e e.source :=
    (lxs H D.bcm).of_le (by simp)
  have hρ : Qg ρ e.source := by
    intro z hz
    exact (M10.dbU (G.slices (T - τ)).abN
      (he.contMDiffAt (e.open_source.mem_nhds hz))).continuousWithinAt
  have hmap : Set.MapsTo C.symm H.carrier e.source := by
    intro Z hZ
    change C (C.symm Z) ∈ H.carrier
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using hZ
  apply (hρ.comp C.symm.continuous.continuousOn hmap).congr
  intro Z hZ
  have hpre : D.bcm.bTr (C.symm Z) ∈ H.carrier := hmap hZ
  have hpull := lxr H D.bcm D.c1w
    (C.symm Z) hpre
  have vKZ : ρ (C.symm Z) =
      eQ3 G D.bcm D.c1w Z hZ := by
    simpa only [C, e, ρ, ContinuousLinearEquiv.apply_symm_apply] using hpull
  exact (D.gAB Z hZ).trans vKZ.symm
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContMDiff ContDiff Bundle Topology intervalIntegral BigOperators
universe u
namespace PoincareMT
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO}
def oXp
    (G : wN n X time I) : Prop :=
  ∀ (T τ₁ τ₂ : ℝ) (x y : G.Point),
    btD G T τ₁ τ₂ x y →
      ∃ L : ℝ, L = aMx G T τ₁ τ₂ x y ∧
        ∃ a ∈ c0P G T τ₁ τ₂ x y, L ≤ a
def oXq
    (G : wN n X time I) : Prop :=
  ∀ (T τ : ℝ) (x : G.Point)
    (E : acB G T x)
    (H : alT G T τ x E)
    (Z : G.Horizontal x), Z ∈ H.carrier →
      ∃ p : zH G T 0 τ x (H.av4 Z),
        Set.EqOn p.curve (fun r => E.gamma Z (Real.sqrt r)) (Set.Icc 0 τ) ∧
        ajV p ∧
        ag5 G p = aMx G T 0 τ x (H.av4 Z)
noncomputable def dCk
    (G : wN n X time I)
    {T τ₁ : ℝ} (x q : G.Point)
    (b : Module.Basis (Fin n) ℝ (G.Horizontal q)) : ℝ :=
  ∑ i, (mvfderiv (gI n)
    (azw G T τ₁ x) q
      (b i).val) ^ 2
noncomputable def ct6
    (G : wN n X time I)
    {T τ₁ τ : ℝ} (x : G.Point)
    (q : (G.slices (T - τ)).Point) : ℝ :=
  (G.wC.at1 (T - τ)).laplacian
    (fun r => aQx G T τ₁ τ x r.val) q
noncomputable def baM
    (G : wN n X time I)
    {T τ : ℝ} (q : (G.slices (T - τ)).Point)
    (l : G.Point → ℝ)
    (v w : G.Horizontal q.val) : ℝ :=
  let j := (G.slices (T - τ)).aoE q
  aO.k8 (G.wC.at1 (T - τ))
    (fun r => l r.val) q (j.symm v) (j.symm w)
structure oYc
    (G : wN n X time I)
    (T τ : ℝ) (x : G.Point) (E : acB G T x)
    (H : alT G T τ x E) (Z : G.Horizontal x)
    (p : zH G T 0 τ x (H.av4 Z)) where
  ai5 : 0 < τ
  lur : Z ∈ H.carrier
  vyT : ajV p
  vyU : p.curve τ = H.av4 Z
  gzK : Module.Basis (Fin n) ℝ (G.Horizontal (H.av4 Z))
  vyV : ∀ i j,
    G.e9.q8.inner (H.av4 Z)
      (gzK i) (gzK j) = if i = j then 1 else 0
  iim : Set G.Point
  vyW : IsOpen iim
  vyX : H.av4 Z ∈ iim
  fh8 : G.Point → ℝ
  vyY : ∀ w ∈ iim,
    fh8 w = azw G T 0 x w
  vyZ :
    Qd (gI n) (𝓘(ℝ, ℝ)) ∞
      fh8 iim
  vy0 :
    Qn (𝓡 n) (𝓘(ℝ, ℝ)) ∞
      (fun q : (G.slices (T - τ)).Point => fh8 q.val)
      (H.ahe Z)
  doq : ℝ → ℝ
  vy1 : ∀ s ∈ Set.Ioo 0 τ,
    doq s = aQB G
      (afA G.wC) (p.curve s)
  vy2 : IntervalIntegrable
    (fun s => s * Real.sqrt s *
      ct5 G p doq s)
    MeasureTheory.volume 0 τ
  vy3 :
    aQB G fh8 (H.av4 Z) =
      aQB G (azw G T 0 x) (H.av4 Z)
  delta : ℝ
  vy4 : delta =
    (n : ℝ) / (2 * τ) -
      afA G.wC (H.av4 Z) -
      bIY G p doq /
        (2 * τ * Real.sqrt τ) -
      ct6 (τ₁ := 0) G x (H.ahe Z)
  vy5 : 0 ≤ delta
  vy6 :
    aQB G (azw G T 0 x) (H.av4 Z) =
      afA G.wC (H.av4 Z) -
        aQx G T 0 τ x (H.av4 Z) / τ +
        bIY G p doq /
          (2 * τ * Real.sqrt τ)
  vy7 :
    dCk (T := T) (τ₁ := 0) G x (H.av4 Z)
      gzK =
      aQx G T 0 τ x (H.av4 Z) / τ -
        bIY G p doq /
          (τ * Real.sqrt τ) -
        afA G.wC (H.av4 Z)
  aUC :
    ct6 (τ₁ := 0) G x (H.ahe Z) ≤
      (n : ℝ) / (2 * τ) -
        afA G.wC (H.av4 Z) -
        bIY G p doq /
          (2 * τ * Real.sqrt τ)
  vy8 :
    aQB G fh8 (H.av4 Z) +
        ct6 (τ₁ := 0) G x (H.ahe Z) -
        ((n : ℝ) / 2 - aQx G T 0 τ x
          (H.av4 Z)) / τ = -delta
  vy9 :
    aQB G fh8 (H.av4 Z) -
        ct6 (τ₁ := 0) G x (H.ahe Z) +
        dCk (T := T) (τ₁ := 0) G x
        (H.av4 Z) gzK +
        - afA G.wC (H.av4 Z) +
        (n : ℝ) / (2 * τ) = delta
  vza :
    2 * ct6 (τ₁ := 0) G x (H.ahe Z) -
        dCk (T := T) (τ₁ := 0) G x
          (H.av4 Z) gzK +
        afA G.wC (H.av4 Z) +
        (aQx G T 0 τ x (H.av4 Z) - (n : ℝ)) / τ =
      -2 * delta
  vzb :
    ct6 (τ₁ := 0) G x (H.ahe Z) =
      (n : ℝ) / (2 * τ) -
        afA G.wC (H.av4 Z) -
        bIY G p doq /
          (2 * τ * Real.sqrt τ) →
    ∀ v w : G.Horizontal (H.av4 Z),
      arB G.wC (H.av4 Z) v w +
        baM G (H.ahe Z)
          fh8
          ((H.bPn Z lur).symm ▸ v)
          ((H.bPn Z lur).symm ▸ w) =
          G.e9.q8.inner (H.av4 Z) v w / (2 * τ)
def oXr
    (G : wN n X time I) : Prop :=
  ∀ (T : ℝ) (x : G.Point) (E : acB G T x)
    (z : G.Horizontal x × ℝ), z ∈ aFx G E →
    ∃ τ : ℝ, ∃ H : alT G T τ x E,
      0 < τ ∧ z.1 ∈ H.carrier ∧ z.2 = Real.sqrt τ ∧
      ∃ p : zH G T 0 τ x (H.av4 z.1),
        ajV p ∧ Nonempty (oYc G T τ x E H z.1 p)
def oXs
    (G : wN n X time I) : Prop :=
  ∀ (T τ₁ τ₂ : ℝ) (x y : G.Point)
    (p : zH G T τ₁ τ₂ x y), 0 < τ₁ →
    ajV p →
    ∀ U : Set G.Point, IsOpen U → y ∈ U →
    U ⊆ {q | τ₁ < T - G.e9.rW q} →
    Qd (gI n) (𝓘(ℝ, ℝ)) ∞
      (azw G T τ₁ x) U →
    MDifferentiableWithinAt (𝓘(ℝ, ℝ)) (gI n)
      p.curve (Set.Icc τ₁ τ₂) τ₁ →
    mfderivWithin (𝓘(ℝ, ℝ)) (gI n) p.curve
      (Set.Icc τ₁ τ₂) τ₁ (1 : ℝ) =
        -G.e9.ajt (p.curve τ₁) + (p.zP τ₁).val →
    let doq := fun s => aQB G
      (afA G.wC) (p.curve s)
    ∃ lxW lxX aDF : ℝ,
      lxX = bIY G p doq ∧
      lxW = Real.rpow (τ₁ / τ₂) (3 / 2 : ℝ) *
        (afA G.wC (p.curve τ₁) +
          G.e9.q8.inner (p.curve τ₁)
            (p.zP τ₁) (p.zP τ₁)) ∧
      aDF = ∫ s in τ₁..τ₂,
        Real.sqrt s * (Real.sqrt s - Real.sqrt τ₁) ^ 2 *
          ct5 G p doq s ∧
      ∃ extension : ahK G p.curve (Set.Ioo τ₁ τ₂)
          p.zP,
        b6c G p extension ∧
      ∃ basis : Module.Basis (Fin n) ℝ (G.Horizontal y),
        (∀ i j, G.e9.q8.inner y (basis i) (basis j) =
          if i = j then 1 else 0) ∧
        aQB G (azw G T τ₁ x) y =
          afA G.wC y -
            aQx G T τ₁ τ₂ x y / τ₂ +
            lxX / (2 * τ₂ * Real.sqrt τ₂) - lxW / 2 ∧
        dCk (T := T) (τ₁ := τ₁) G x y basis =
          aQx G T τ₁ τ₂ x y / τ₂ -
            lxX / (τ₂ * Real.sqrt τ₂) -
            afA G.wC y + lxW ∧
        ∃ q : (G.slices (T - τ₂)).Point, q.val = y ∧
          ct6 (τ₁ := τ₁) G x q ≤
            (n : ℝ) /
                (2 * Real.sqrt τ₂ * (Real.sqrt τ₂ - Real.sqrt τ₁)) -
              afA G.wC y -
              aDF / (2 * Real.sqrt τ₂ * (Real.sqrt τ₂ - Real.sqrt τ₁) ^ 2)
def oXt
    (G : wN n X time I) : Prop :=
  ∀ (T τ : ℝ) (x : G.Point) (E : acB G T x)
    (H : alT G T τ x E),
    Nonempty (cmE G T τ x E H)
def ltA
    (G : wN n X time I) : Prop :=
  ∀ (T : ℝ) (x : G.Point) (E : acB G T x)
    (iE : ℝ), 0 < iE →
    ∀ cBd : alT G T iE x E,
      ∀ τ, 0 < τ → τ ≤ iE →
      ∃ Hτ : alT G T τ x E,
        cBd.carrier ⊆ Hτ.carrier ∧
          eQu G T x iE cBd ≤
          eQu G T x τ Hτ
def oXN
    (G : wN n X time I)
    (f : G.Point → ℝ) (z₀ : G.Point)
    (U : Set G.Point) : Prop :=
  IsOpen U ∧ z₀ ∈ U ∧
    U ⊆ (extChartAt (gI n) z₀).source ∧
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ a ∈ U, ∀ b ∈ U,
        |f a - f b| ≤ C *
          ‖(extChartAt (gI n) z₀) a -
            (extChartAt (gI n) z₀) b‖
def oXu
    (G : wN n X time I) : Prop :=
  ∀ (T τ : ℝ) (x : G.Point) (E : acB G T x)
    (H : alT G T τ x E) (Z : G.Horizontal x), Z ∈ H.carrier →
    ∀ N F₀ : Set G.Point,
      IsOpen N → H.av4 Z ∈ N →
      N ⊆ {q | 0 < T - G.e9.rW q} →
      N ⊆ F₀ →
      (∀ q ∈ N, ∃ p : zH G T 0
          (T - G.e9.rW q) x q,
        ajV p ∧
        ∀ s ∈ Set.Icc 0 (T - G.e9.rW q), p.curve s ∈ F₀) →
      (∃ C_R : ℝ, 0 ≤ C_R ∧
        ∀ q ∈ F₀, ∀ v u : G.Horizontal q,
          |arB G.wC q v u| ≤ C_R *
            Real.sqrt (G.e9.q8.inner q v v) *
            Real.sqrt (G.e9.q8.inner q u u)) →
      (∃ o2j : ℝ, 0 ≤ o2j ∧
        ∀ q ∈ F₀, ∀ v : G.Horizontal q,
          |aKR G q v.val| ≤ o2j *
            Real.sqrt (G.e9.q8.inner q v v)) →
      ∃ U : Set G.Point, IsOpen U ∧
        H.av4 Z ∈ U ∧ U ⊆ N ∧
        oXN G
          (azw G T 0 x) (H.av4 Z) U
def jEC
    (G : wN n X time I) : Prop :=
  ∀ (T : ℝ) (x : G.Point) (E : acB G T x)
    (B : Set (G.Horizontal x)) (K : Set G.Point)
    (δ : ℝ), 0 < δ → Set.Icc (T - δ) T ⊆ I.domain → Qp B →
    Qp K →
    (∃ O : Set G.Point, IsOpen O ∧ x ∈ O ∧ O ⊆ K) →
    (∃ R : ℝ, 0 ≤ R ∧ ∀ Z, Z ∈ B →
      G.e9.q8.inner x Z Z ≤ R) →
    (∃ C : ℝ, 0 ≤ C ∧ ∀ p : G.Point,
      G.e9.rW p ∈ Set.Icc (T - δ) T →
        bfH G.wC p ≤ C) →
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ τ₀ ≤ δ ∧
      ∀ τ, 0 < τ → τ < τ₀ →
        ∃ H : alT G T τ x E, B ⊆ H.carrier ∧
          ∀ Z, Z ∈ B → ∀ s ∈ Set.Icc 0 τ,
            E.gamma Z (Real.sqrt s) ∈ K
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology intervalIntegral
universe u
namespace PoincareMT.asF
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qb ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : ℝ → RiemannianMetric n M} {I : mO}
  (P : asF g I)
theorem vwp
    (t : (P.product.oZ.interval I).Point) (x : M) :
    mfderiv (gI n) (𝓡 n) P.aaF
        (P.product.amx.tol9 (t, x))
        (P.product.e9.ajt
          (P.product.amx.tol9 (t, x))) = 0 := by
  have hcomp := mfderiv_comp t
    (P.ihW.mdifferentiable (by simp)
      (P.product.amx.tol9 (t, x)))
    ((P.product.amx.bAu x).mdifferentiable (by simp) t)
  have heq : P.aaF ∘
      (fun s => P.product.amx.tol9 (s, x)) = fun _ => x := by
    funext s
    exact P.ihU s x
  rw [heq, mfderiv_const] at hcomp
  have hv := congrArg (fun L => L ((P.product.oZ.interval I).apD t))
    hcomp
  change 0 = mfderiv (gI n) (𝓡 n) P.aaF
      (P.product.amx.tol9 (t, x))
      (mfderiv (𝓡∂ 1) (gI n)
        (fun s => P.product.amx.tol9 (s, x)) t
        ((P.product.oZ.interval I).apD t)) at hv
  rw [P.product.amx.bqJ] at hv
  exact hv.symm
theorem oXA
    (t : (P.product.oZ.interval I).Point) (x : M)
    (v : Qa (𝓡 n) x) :
    mfderiv (gI n) (𝓡 n) P.aaF
        (P.product.amx.tol9 (t, x))
        (P.product.aGg.abS t x v).val = v := by
  have hs : Jb (𝓡 n) (gI n) ∞
      (fun y => P.product.amx.tol9 (t, y)) :=
    P.product.amx.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hcomp := mfderiv_comp x
    (P.ihW.mdifferentiable (by simp)
      (P.product.amx.tol9 (t, x)))
    (hs.mdifferentiable (by simp) x)
  have heq : P.aaF ∘
      (fun y => P.product.amx.tol9 (t, y)) = id := by
    funext y
    exact P.ihU t y
  rw [heq, mfderiv_id] at hcomp
  have hv := congrArg (fun L => L v) hcomp
  change v = mfderiv (gI n) (𝓡 n) P.aaF
      (P.product.amx.tol9 (t, x))
      (mfderiv (𝓡 n) (gI n)
        (fun y => P.product.amx.tol9 (t, y)) x v) at hv
  rw [← P.product.aGg.abS_eq] at hv
  exact hv.symm
theorem oXy (p : P.product.e9.Point) :
    mfderiv (gI n) (𝓡 n) P.aaF p
      (P.product.e9.ajt p) = 0 := by
  obtain ⟨⟨t, x⟩, rfl⟩ := P.ltD p
  exact P.vwp t x
theorem oXz (p : P.product.e9.Point)
    (v w : P.product.e9.Horizontal p) :
    (g (P.product.e9.rW p)).inner (P.aaF p)
        (mfderiv (gI n) (𝓡 n) P.aaF p v.val)
        (mfderiv (gI n) (𝓡 n) P.aaF p w.val) =
      P.product.e9.q8.inner p v w := by
  obtain ⟨⟨t, x⟩, rfl⟩ := P.ltD p
  obtain ⟨v, rfl⟩ := (P.product.aGg.abS t x).surjective v
  obtain ⟨w, rfl⟩ := (P.product.aGg.abS t x).surjective w
  erw [P.product.amx.asE, P.ihU,
    P.oXA, P.oXA]
  simpa only [P.product.dQ4] using P.product.aGg.ahN t x v w
theorem jED (c : a82 g)
    (p : P.product.e9.Point) :
    afA P.aIM p =
      (c (P.product.e9.rW p)).aF (P.aaF p) := by
  obtain ⟨t, x⟩ := p
  have hs := (c t.val).av9
    (P.aIM.at1 t.val) isOpen_univ
    (P.product.ag2 t).contMDiff.contMDiffOn
    (fun y _ u v => (P.product.dBx t y u v).symm) (Set.mem_univ x)
  have heq : P.product.ag2 t x =
      (⟨(t, x), rfl⟩ : (P.product.slices t.val).Point) := by
    apply Subtype.ext
    exact P.product.b1d t x
  rw [heq] at hs
  exact hs.symm
theorem vwq
    (h : a0G P.aIM)
    {T τ₁ τ₂ : ℝ} {x y : (P.toacL h).Point}
    (p : zH (P.toacL h) T τ₁ τ₂ x y)
    {s : ℝ} (hs : s ∈ Set.Ioo τ₁ τ₂) :
    jV (P.aaF ∘ p.curve) s =
      mfderiv (gI n) (𝓡 n) P.aaF (p.curve s)
        (p.zP s).val := by
  have hd := (p.a2Y.mdifferentiableOn (by simp) s hs).mdifferentiableAt
    (isOpen_Ioo.mem_nhds hs)
  have hc := mfderiv_comp s
    (P.ihW.mdifferentiable (by simp) (p.curve s)) hd
  unfold jV
  rw [hc]
  change mfderiv (gI n) (𝓡 n) P.aaF (p.curve s)
      (mfderiv 𝓘(ℝ) (gI n) p.curve s (1 : ℝ)) = _
  erw [p.a5B s hs,
    map_add, map_neg, P.oXy, neg_zero, zero_add]
theorem vwr
    (F : bY n M I.domain) (P : asF F.metric I)
    (h : a0G P.aIM)
    {T τ₁ τ₂ : ℝ} {x y : (P.toacL h).Point}
    (p : zH (P.toacL h) T τ₁ τ₂ x y)
    {s : ℝ} (hs : s ∈ Set.Ioo τ₁ τ₂) :
    aBX F T (P.aaF ∘ p.curve) s =
      aD5 (P.toacL h) p.curve p.zP s := by
  have ht : P.product.e9.rW (p.curve s) = T - s :=
    p.ay6 s ⟨hs.1.le, hs.2.le⟩
  unfold aBX aD5
  erw [P.vwq h p hs, ← ht,
    P.oXz, ← P.jED F.connection]
  rfl
noncomputable def ltE
    (F : bY n M I.domain) (P : asF F.metric I)
    (h : a0G P.aIM)
    {T τ₁ τ₂ : ℝ} (hT : T ∈ I.domain) {x y : (P.toacL h).Point}
    (p : zH (P.toacL h) T τ₁ τ₂ x y) :
    adA F T τ₁ τ₂ where
  curve := P.aaF ∘ p.curve
  nonnegative := p.akW
  ordered := p.ad4
  bhj := hT
  agF := by
    intro s hs
    rw [← p.ay6 s hs]
    exact (p.curve s).1.property
  continuous := P.oXB.comp_continuousOn p.bqM
  regular := P.ihW.of_le (by simp) |>.comp_contMDiffOn p.a2Y
  a1G := p.a7U.congr_uIoo (by
    intro s hs
    exact (P.vwr F h p
      (by simpa only [Set.uIoo_of_le p.ad4.le] using hs)).symm)
@[simp] theorem ae3N
    (F : bY n M I.domain) (P : asF F.metric I)
    (h : a0G P.aIM)
    {T τ₁ τ₂ : ℝ} (hT : T ∈ I.domain) {x y : (P.toacL h).Point}
    (p : zH (P.toacL h) T τ₁ τ₂ x y) :
    (P.ltE F h hT p).curve = P.aaF ∘ p.curve := rfl
end PoincareMT.asF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} (p : zH G T τ₁ τ₂ x y)
  (b : G.jN.index)
  (lift : G.Point → (G.oZ.interval (G.jN.interval b)).Point ×
    G.jN.wA b) (η : ℝ → Qb ℝ (Fin n))
theorem vC8
    (hp : Qd (𝓘(ℝ, ℝ)) (gI n) ∞ p.curve (Ioo τ₁ τ₂))
    {U : Set G.Point} (hU : IsOpen U)
    (hlift : Qd (gI n) (gI n) ∞ lift U)
    (hη : Qx ℝ ∞ η) {z : ℝ × ℝ} (ht : z.1 ∈ Ioo τ₁ τ₂)
    (hsrc : p.curve z.1 ∈ U)
    (hshift : (lift (p.curve z.1)).2.val + z.2 • η z.1 ∈ G.jN.wA b) :
    Qn ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (gI n) ∞
      (fun w : ℝ × ℝ => cA3 p b lift η w.2 w.1) z := by
  have hbase : Qn ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (gI n) ∞
      (fun w : ℝ × ℝ => p.curve w.1) z :=
    ((hp _ ht).contMDiffAt (isOpen_Ioo.mem_nhds ht)).comp z contMDiffAt_fst
  have hL := ((hlift _ hsrc).contMDiffAt (hU.mem_nhds hsrc)).comp z hbase
  have hv : Qn ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (𝓡 n) ∞
      (fun w : ℝ × ℝ => w.2 • η w.1) z :=
    contMDiffAt_snd.smul (hη.contMDiff.contMDiffAt.comp z contMDiffAt_fst)
  have hS := (((G.jN.wA b).dCp _ hshift).contMDiffAt
    ((G.jN.wA b).d84.mem_nhds hshift)).comp z
      (hL.snd.prodMk hv)
  exact (G.jN.cylinder b).smooth.contMDiffAt.comp z (hL.fst.prodMk hS)
theorem oY4
    (hp : Qd (𝓘(ℝ, ℝ)) (gI n) ∞ p.curve (Ioo τ₁ τ₂))
    {U : Set G.Point} (hU : IsOpen U)
    (hlift : Qd (gI n) (gI n) ∞ lift U)
    (hright : ∀ q ∈ U, (G.jN.cylinder b).tol9 (lift q) = q)
    (hη : Qx ℝ ∞ η) (hsrc : ∀ t ∈ tsupport η, p.curve t ∈ U) {P : Set ℝ}
    (hshift : ∀ t ∈ tsupport η, ∀ v ∈ P,
      (lift (p.curve t)).2.val + v • η t ∈ G.jN.wA b) :
    Qd ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (gI n) ∞
      (fun z : ℝ × ℝ => bhw p b lift η z.2 z.1) (Ioo τ₁ τ₂ ×ˢ P) := by
  have hbase : Qd ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (gI n) ∞
      (fun z : ℝ × ℝ => p.curve z.1) (Ioo τ₁ τ₂ ×ˢ P) :=
    hp.comp contMDiffOn_fst (fun _ hz => hz.1)
  intro z hz
  by_cases hs : z.1 ∈ tsupport η
  · have lvI : Qn ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (gI n) ∞
        (fun w : ℝ × ℝ => p.curve w.1) z :=
      ((hp _ hz.1).contMDiffAt (isOpen_Ioo.mem_nhds hz.1)).comp z contMDiffAt_fst
    have abf := lvI.continuousAt
    have heq : (fun w : ℝ × ℝ => bhw p b lift η w.2 w.1) =ᶠ[𝓝 z]
        (fun w : ℝ × ℝ => cA3 p b lift η w.2 w.1) := by
      filter_upwards [abf.preimage_mem_nhds (hU.mem_nhds (hsrc _ hs))] with w hw
      exact fh6 p b lift η (hright _ hw) w.2
    exact ((vC8 p b lift η hp hU hlift hη hz.1
      (hsrc _ hs) (hshift _ hs _ hz.2)).congr_of_eventuallyEq heq).contMDiffWithinAt
  · have heq : (fun w : ℝ × ℝ => bhw p b lift η w.2 w.1) =ᶠ[𝓝 z]
        (fun w => p.curve w.1) := by
      filter_upwards [((isClosed_tsupport η).isOpen_compl.preimage continuous_fst).mem_nhds hs]
        with w hw
      exact eQH p b lift η hw w.2
    exact (hbase z hz).congr_of_eventuallyEq
      (heq.filter_mono nhdsWithin_le_nhds) heq.eq_of_nhds
theorem vC9 (s : ℝ) :
    mfderiv (𝓘(ℝ, ℝ)) (gI n) (fun v => cA3 p b lift η v s) 0 1 =
      ((G.jN.metric b).abS
        (lift (p.curve s)).1 (lift (p.curve s)).2 (η s)).val := by
  let c := (lift (p.curve s)).2
  let t := (lift (p.curve s)).1
  let f := fun q : G.jN.wA b => (G.jN.cylinder b).tol9 (t, q)
  have hf : Jb (𝓡 n) (gI n) ∞ f :=
    (G.jN.cylinder b).smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hshift := (G.jN.wA b).luG c (η s)
  have hd := mfderiv_comp_apply_of_eq (x := (0 : ℝ))
    (hf.mdifferentiable (by simp) c) (hshift.mdifferentiableAt (by simp))
    (show (G.jN.wA b).bCZ c ((0 : ℝ) • η s) = c by
      rw [zero_smul, TopologicalSpace.Opens.cIL]) (1 : ℝ)
  rw [TopologicalSpace.Opens.oYz] at hd
  simpa only [f, c, t, Function.comp_def, cA3, zero_smul,
    TopologicalSpace.Opens.cIL, (G.jN.metric b).abS_eq]
    using hd
theorem oZQ
    (hright : ∀ s ∈ tsupport η,
      (G.jN.cylinder b).tol9 (lift (p.curve s)) = p.curve s) (s : ℝ) :
    mfderiv (𝓘(ℝ, ℝ)) (gI n)
      (fun v => bhw p b lift η v s) 0 1 =
      ((G.jN.metric b).abS
        (lift (p.curve s)).1 (lift (p.curve s)).2 (η s)).val := by
  by_cases hs : s ∈ tsupport η
  · have heq : (fun v => bhw p b lift η v s) =
        (fun v => cA3 p b lift η v s) :=
      funext (fun v => fh6 p b lift η (hright s hs) v)
    rw [heq]
    exact vC9 p b lift η s
  · have heq : (fun v => bhw p b lift η v s) =
        (fun _ : ℝ => p.curve s) :=
      funext (fun v => eQH p b lift η hs v)
    rw [heq, image_eq_zero_of_notMem_tsupport hs, map_zero]
    simp only [mfderiv_const, zero_apply, Submodule.coe_zero]
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace Poincare.bY.ad8
open PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qb ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {J : Set ℝ}
theorem wAw
    (hC : ai0.{u}) (F : bY n M J)
    {t : ℝ} (ht : t ∈ interior J) (x : M)
    (u v : Qa (𝓡 n) x) :
    letI : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
      ⟨(F.metric t).toRiemannianMetric⟩
    let D := F.connection t
    let b := (F.metric t).orthonormalBasis x
    let wAK : r6 n M 3 := fun y z =>
      deriv (fun s => akR (F.connection s) y (z 0) (z 1) (z 2)) t
    let A := fun z : Qa (𝓡 n) x => deriv (fun s =>
      (F.connection s).connection (FiberBundle.extend (Qb ℝ (Fin n)) z) x) t
    Qj
      (fun s => (F.metric s).ak7 ((F.connection s).j7
        (fun y z => akR (F.connection s) y (z 0) (z 1) (z 2))) x ![u, v])
      ((∑ i, (D.j7 wAK x ![b i, b i, u, v] -
          (akR D x (A (b i) (b i)) u v +
            akR D x (b i) (A u (b i)) v +
            akR D x (b i) u (A v (b i))))) +
        2 * ∑ i, ∑ j, D.e4 x (b i) (b j) *
          D.j7
            (fun y z => akR D y (z 0) (z 1) (z 2)) x ![b i, b j, u, v]) t := by
  let : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
    ⟨(F.metric t).toRiemannianMetric⟩
  let T : ℝ → r6 n M 3 := fun s y z =>
    akR (F.connection s) y (z 0) (z 1) (z 2)
  let W : ℝ → r6 n M 3 := fun s y z =>
    deriv (fun r => T r y z) s
  let A := fun (y : M) (z : Qa (𝓡 n) y) => deriv (fun s =>
    (F.connection s).connection (FiberBundle.extend (Qb ℝ (Fin n)) z) y) t
  let Q : ℝ → r6 n M 4 := fun _ y z =>
    (F.connection t).j7 (W t) y z -
      ∑ i : Fin 3, T t y (Function.update (fun j => z j.succ) i (A y (z i.succ) (z 0)))
  have hT (s) := dDD (F.connection s)
    (hC.acO n M (F.metric s) (F.connection s))
  have hreg (y : M) (X : Fin 3 → (z : M) → Qa (𝓡 n) z)
      (hX : ∀ i, Qn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞
        (T% (X i)) y) := jLN hC F ht hX
  have hW (y : M) (z : Fin 3 → Qa (𝓡 n) y) :
      Qj (fun s => T s y z) (W t y z) t :=
    (gD6 hC F ht y (z 0) (z 1) (z 2)).differentiableAt.hasDerivAt
  have hQ (z : Fin 4 → Qa (𝓡 n) x) :
      Qj (fun s => (F.connection s).j7 (T s) x z)
        (Q t x z) t := by
    have h := F.jMV ht x hT hreg hW
      (z 0) (fun i => z i.succ)
    have heq : Fin.cons (z 0) (fun i : Fin 3 => z i.succ) = z := by
      ext i
      exact Fin.cases rfl (fun _ => rfl) i
    simpa only [heq, Q, A] using h
  have h := F.dQH (T := fun s =>
      (F.connection s).j7 (T s)) (W := Q) ht x
    (fun s => (hC.acO n M (F.metric s) (F.connection s)).2.2.1 _ _ (hT s))
    hQ ![u, v]
  convert h using 1
  simp only [RiemannianMetric.ak7, Q, Fin.sum_univ_three,
    Matrix.Fin.cons_vecCons, Matrix.cons_val_zero, T, W, A]
  rfl
theorem wAL
    (hC : ai0.{u}) (F : bY n M J)
    {t : ℝ} (ht : t ∈ interior J) (x : M)
    (u v : Qa (𝓡 n) x) :
    let D := F.connection t
    let e := (F.metric t).orthonormalBasis x
    let P : ℝ → r6 n M 3 := fun s y z =>
      akR (F.connection s) y (z 0) (z 1) (z 2)
    F.aIL (fun s => (F.metric s).ak7
        ((F.connection s).j7 (P s))) t x ![u, v] -
      (F.metric t).ak7 (D.j7 (F.aIL P t)) x ![u, v] =
      2 * (∑ i, ∑ j, D.e4 x (e i) (e j) *
        D.j7 (P t) x ![e i, e j, u, v]) +
      2 * (∑ k, ∑ i, ∑ j, D.jW x (e k) (e i) u (e j) *
        D.j7 (P t) x ![e i, e k, e j, v]) +
      2 * (∑ k, ∑ i, ∑ j, D.jW x (e k) (e i) v (e j) *
        D.j7 (P t) x ![e i, e k, u, e j]) := by
  let D := F.connection t
  let e := (F.metric t).orthonormalBasis x
  let P : ℝ → r6 n M 3 := fun s y z =>
    akR (F.connection s) y (z 0) (z 1) (z 2)
  let W : ℝ → r6 n M 3 := fun s y z =>
    deriv (fun r => P r y z) s
  let Q : ℝ → r6 n M 4 := fun s =>
    (F.connection s).j7 (P s)
  let wAM : ℝ → r6 n M 4 := fun s y z =>
    deriv (fun r => Q r y z) s
  have hD := hC.acO n M (F.metric t) D
  have hP (s) := dDD (F.connection s)
    (hC.acO n M (F.metric s) (F.connection s))
  have hreg (y : M) (X : Fin 3 → (z : M) → Qa (𝓡 n) z)
      (hX : ∀ i, Qn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞
        (T% (X i)) y) := jLN hC F ht hX
  have hW (y : M) (z : Fin 3 → Qa (𝓡 n) y) :
      Qj (fun s => P s y z) (W t y z) t :=
    (gD6 hC F ht y (z 0) (z 1) (z 2)).differentiableAt.hasDerivAt
  have hQ (s) : vX (Q s) :=
    (hC.acO n M (F.metric s) (F.connection s)).2.2.1 _ _ (hP s)
  have wAN (y : M) (z : Fin 4 → Qa (𝓡 n) y) :
      Qj (fun s => Q s y z) (wAM t y z) t := by
    have h := F.jMV ht y hP hreg hW
      (z 0) (fun i => z i.succ)
    have hz : Fin.cons (z 0) (fun i : Fin 3 => z i.succ) = z := by
      ext i
      exact Fin.cases rfl (fun _ => rfl) i
    rw [hz] at h
    exact h.differentiableAt.hasDerivAt
  have htrace := F.lGM hC ht hQ wAN x u v
  have kq (i j) : (∑ k, D.jW x (e k) (e i) (e k) (e j)) =
      D.e4 x (e i) (e j) := by
    apply Finset.sum_congr rfl
    intro k _
    rw [(hD.2.2.2.1 x (e k) (e i) (e k) (e j)).2.1,
      (hD.2.2.2.1 x (e k) (e j) (e k) (e i)).1,
      (hD.2.2.2.1 x (e k) (e j) (e i) (e k)).2.1,
      (hD.2.2.2.1 x (e i) (e k) (e k) (e j)).1, neg_neg]
  have fO : (∑ k, ∑ i, ∑ j, D.jW x (e k) (e i) (e k) (e j) *
        Q t x ![e i, e j, u, v]) =
      ∑ i, ∑ j, D.e4 x (e i) (e j) * Q t x ![e i, e j, u, v] := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_mul, kq]
  dsimp only
  change F.aIL (fun s => (F.metric s).ak7 (Q s)) t x ![u, v] -
    (F.metric t).ak7 (D.j7 (F.aIL P t)) x ![u, v] = _
  rw [htrace]
  change (∑ i, F.aIL Q t x ![e i, e i, u, v]) -
    (∑ i, D.j7 (F.aIL P t) x ![e i, e i, u, v]) = _
  rw [← Finset.sum_sub_distrib]
  have oR (i) := wAO hC F ht x (e i) (e i) u v
  change ∀ i, F.aIL Q t x ![e i, e i, u, v] -
    D.j7 (F.aIL P t) x ![e i, e i, u, v] = _ at oR
  simp_rw [oR]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  dsimp only [D, e, Q, P] at fO
  rw [fO]
theorem wAf
    (hC : ai0.{u}) (F : bY n M J)
    {t : ℝ} (ht : t ∈ interior J) (x : M)
    (u v : Qa (𝓡 n) x) :
    let D := F.connection t
    let e := (F.metric t).orthonormalBasis x
    let P : ℝ → r6 n M 3 := fun s y z =>
      akR (F.connection s) y (z 0) (z 1) (z 2)
    F.aIL (fun s => (F.metric s).ak7
        ((F.connection s).j7 (P s))) t x ![u, v] =
      (F.metric t).ak7 (D.j7 (fkT D)) x ![u, v] +
      2 * (∑ i, ∑ j, D.e4 x (e i) (e j) *
        D.j7 (P t) x ![e i, e j, u, v]) +
      2 * (∑ k, ∑ i, ∑ j, D.jW x (e k) (e i) u (e j) *
        D.j7 (P t) x ![e i, e k, e j, v]) +
      2 * (∑ k, ∑ i, ∑ j, D.jW x (e k) (e i) v (e j) *
        D.j7 (P t) x ![e i, e k, u, e j]) := by
  have h := wAL hC F ht x u v
  dsimp only at h ⊢
  rw [pmz hC F ht] at h
  linarith only [h]
end Poincare.bY.ad8
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open scoped Manifold ContDiff Bundle Topology BigOperators
open Matrix Filter
universe u
namespace Poincare.bY.ad8
open PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qb ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
lemma ioA
    (D : aO g) (hD : D.adt) (τ : ℝ) :
    vX (fun y (z : Fin 2 → Qa (𝓡 n) y) =>
      aLs D τ y (z 0) (z 1)) := by
  let P : r6 n M 3 := fun y z =>
    akR D y (z 0) (z 1) (z 2)
  have hB : vX (g.ak7 (D.j7 P)) :=
    (D.a3P (dDD D hD)).ak7
  have hC := D.jMS hD
  have hQ := hD.2.1.const_mul (2 * τ)⁻¹
  convert (hB.add hC).add hQ using 1
  funext y z
  rw [jMR D hD]
  dsimp only [RiemannianMetric.ak7, P]
  have hz : z = ![z 0, z 1] := by ext i; fin_cases i <;> rfl
  rw [hz]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have aCw (a b c d : Qa (𝓡 n) y) :
      D.jW y a b c d = D.jW y b a d c := by
    rw [(hD.2.2.2.1 y a b c d).2.1, (hD.2.2.2.1 y c d a b).1,
      (hD.2.2.2.1 y c d b a).2.1, (hD.2.2.2.1 y b a c d).1, neg_neg]
  simp_rw [aCw (g.orthonormalBasis y _) (z 0) (g.orthonormalBasis y _) (z 1)]
  simp [aO.v9, div_eq_mul_inv, mul_comm]
private def gD7 {I : Type} : ((I × I) ⊕ I) → ((I × I) ⊕ I) → ℕ
  | .inl _, .inl _ => 4
  | .inl _, .inr _ => 3
  | .inr _, .inl _ => 3
  | .inr _, .inr _ => 2
private def fkQ {I : Type} :
    (i j : (I × I) ⊕ I) → Fin (gD7 i j) → I
  | .inl ab, .inl cd => ![ab.1, ab.2, cd.1, cd.2]
  | .inl ab, .inr c => ![ab.1, ab.2, c]
  | .inr a, .inl bc => ![bc.1, bc.2, a]
  | .inr a, .inr b => ![a, b]
private def eS8 {I : Type}
    (R : r6 n M 4) (P : r6 n M 3)
    (B : r6 n M 2) :
    (i j : (I × I) ⊕ I) → r6 n M (gD7 i j)
  | .inl _, .inl _ => R
  | .inl _, .inr _ => P
  | .inr _, .inl _ => P
  | .inr _, .inr _ => B
private lemma lJl {α β : Type*} (f : α → β) (a b : α) :
    (fun l : Fin 2 => f (![a, b] l)) = ![f a, f b] := by
  ext l; fin_cases l <;> rfl
private lemma lJm {α β : Type*} (f : α → β) (a b c : α) :
    (fun l : Fin 3 => f (![a, b, c] l)) = ![f a, f b, f c] := by
  ext l; fin_cases l <;> rfl
private lemma lJn {α β : Type*} (f : α → β) (a b c d : α) :
    (fun l : Fin 4 => f (![a, b, c, d] l)) = ![f a, f b, f c, f d] := by
  ext l; fin_cases l <;> rfl
omit [Qf (𝓡 n) ∞ M] in
private lemma pl4 {I : Type}
    (R : r6 n M 4) (P : r6 n M 3)
    (B : r6 n M 2) (y : M) (e : I → Qa (𝓡 n) y) :
    (fun i j => eS8 R P B i j y (fun l => e (fkQ i j l))) =
      Matrix.fromBlocks (fun ab cd : I × I => R y ![e ab.1, e ab.2, e cd.1, e cd.2])
        (fun ab c => P y ![e ab.1, e ab.2, e c])
        (fun a bc => P y ![e bc.1, e bc.2, e a]) (fun a b => B y ![e a, e b]) := by
  ext (ab | a) (cd | c) <;>
    simp only [eS8, fkQ, gD7,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      lJl, lJm, lJn]
theorem wyX [T2Space M]
    {I : Type} [Fintype I] (D : aO g)
    {R : r6 n M 4} {P : r6 n M 3}
    {B : r6 n M 2}
    (hR : vX R) (hP : vX P)
    (hB : vX B)
    (x : M) (v : I → Qa (𝓡 n) x)
    (hpos : ∀ᶠ y in 𝓝 x, ∀ e : I → Qa (𝓡 n) y,
      (Matrix.fromBlocks (fun ab cd : I × I => R y ![e ab.1, e ab.2, e cd.1, e cd.2])
        (fun ab c => P y ![e ab.1, e ab.2, e c])
        (fun a bc => P y ![e bc.1, e bc.2, e a])
        (fun a b => B y ![e a, e b])).PosSemidef)
    (U : I → I → ℝ) (W : I → ℝ)
    (aag : (∑ a, ∑ b, B x ![v a, v b] * W a * W b) +
      2 * (∑ a, ∑ b, ∑ c, P x ![v a, v b, v c] * U a b * W c) +
      (∑ a, ∑ b, ∑ c, ∑ d, R x ![v a, v b, v c, v d] * U a b * U c d) = 0)
    (A : I → I → Qa (𝓡 n) x) :
    0 ≤ (∑ a, ∑ b, D.agS B x ![v a, v b] * W a * W b) +
      2 * (∑ a, ∑ b, ∑ c, D.agS P x ![v a, v b, v c] * U a b * W c) +
      (∑ a, ∑ b, ∑ c, ∑ d,
        D.agS R x ![v a, v b, v c, v d] * U a b * U c d) +
      4 * (∑ a, ∑ b, ∑ c, ∑ d,
        U a b * D.j7 R x ![A c d, v a, v b, v c, v d]) +
      4 * (∑ a, ∑ b, ∑ c,
        W c * D.j7 P x ![A a b, v a, v b, v c]) +
      2 * (∑ a, ∑ b, ∑ c, ∑ d,
        R x ![v a, v b, v c, v d] * g.inner x (A a b) (A c d)) := by
  let z : ((I × I) ⊕ I) → ℝ := Sum.elim (fun ab => U ab.1 ab.2) W
  let V : ((I × I) ⊕ I) → Qa (𝓡 n) x :=
    Sum.elim (fun ab => A ab.1 ab.2) (fun _ => 0)
  have hT : ∀ i j : (I × I) ⊕ I, vX (eS8 R P B i j) := by
    rintro (ab | a) (cd | c)
    · exact hR
    · exact hP
    · exact hP
    · exact hB
  have hn : z ⬝ᵥ ((fun i j => eS8 R P B i j x
      (fun l => v (fkQ i j l))) *ᵥ z) = 0 := by
    rw [pl4]
    exact (fTY
      (fun a b c d => R x ![v a, v b, v c, v d])
      (fun a b c => P x ![v a, v b, v c])
      (fun a b => B x ![v a, v b]) U W).trans aag
  have hp : ∀ᶠ y in 𝓝 x, ∀ e : I → Qa (𝓡 n) y,
      Matrix.PosSemidef (fun i j => eS8 R P B i j y
        (fun l => e (fkQ i j l))) := by
    filter_upwards [hpos] with y hy e
    rw [pl4]
    exact hy e
  have h := wyY D gD7 (eS8 R P B)
    hT fkQ x v hp z hn V
  have hΔ : (∑ i, ∑ j, z i * D.agS (eS8 R P B i j) x
      (fun l => v (fkQ i j l)) * z j) =
      (∑ a, ∑ b, D.agS B x ![v a, v b] * W a * W b) +
      2 * (∑ a, ∑ b, ∑ c, D.agS P x ![v a, v b, v c] * U a b * W c) +
      (∑ a, ∑ b, ∑ c, ∑ d,
        D.agS R x ![v a, v b, v c, v d] * U a b * U c d) := by
    have he := fTY
      (fun a b c d => D.agS R x ![v a, v b, v c, v d])
      (fun a b c => D.agS P x ![v a, v b, v c])
      (fun a b => D.agS B x ![v a, v b]) U W
    convert he using 1
    simp only [dotProduct, mulVec, Fintype.sum_sum_type, Fintype.sum_prod_type,
      z, Sum.elim_inl, Sum.elim_inr, eS8, fkQ, gD7,
      lJl, lJm, lJn,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Finset.mul_sum, Finset.sum_add_distrib, mul_add, mul_assoc]
  rw [hΔ] at h
  have hzero {k : ℕ} {T : r6 n M k}
      (hT : vX T) (w : Fin k → Qa (𝓡 n) x) :
      D.j7 T x (Matrix.vecCons 0 w) = 0 := by
    obtain ⟨L, hL⟩ := (D.a3P hT).1 x
    change D.j7 T x (Fin.cons 0 w) = 0
    rw [← Fin.update_cons_zero (x := (0 : TangentSpace (𝓡 n) x)), hL, L.map_update_zero]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, z, V,
    Sum.elim_inl, Sum.elim_inr, eS8, fkQ, gD7,
    lJl, lJm, lJn, hzero hP, hzero hB,
    map_zero, _root_.zero_apply, mul_zero, Finset.sum_const_zero,
    add_zero, Finset.sum_add_distrib, Matrix.Fin.cons_vecCons] at h
  have fT1 : (∑ c, ∑ a, ∑ b,
      W c * D.j7 P x ![A a b, v a, v b, v c]) =
      ∑ a, ∑ b, ∑ c,
        W c * D.j7 P x ![A a b, v a, v b, v c] := by
    rw [Finset.sum_comm_cycle, Finset.sum_comm_cycle]
  rw [fT1] at h
  linarith only [h]
end Poincare.bY.ad8
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
set_option synthInstance.maxHeartbeats 400000
open Set Filter Metric TopologicalSpace
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.RiemannianMetric
theorem pi1
    {n : ℕ} (U : Opens (Qb ℝ (Fin n)))
    (B : ℝ × Qb ℝ (Fin n) →
      Qb ℝ (Fin n) →L[ℝ] Qb ℝ (Fin n) →L[ℝ] ℝ)
    (hB : Qh ℝ ∞ B (Iic 0 ×ˢ (U : Set (Qb ℝ (Fin n)))))
    (hsymm : ∀ t ≤ 0, ∀ x ∈ U, ∀ v w, B (t, x) v w = B (t, x) w v)
    (jG : ∀ t ≤ 0, ∀ x ∈ U, ∃ c : ℝ, 0 < c ∧
      ∀ v, c * ‖v‖ ^ 2 ≤ B (t, x) v v) :
    ∃ g : ℝ → RiemannianMetric n U, ahF g (Iic 0) ∧
      ∀ t ≤ 0, ∀ (x : U) (v w : Qa (𝓡 n) x),
        (g t).inner x v w = B (t, x) v w := by
  have sO (t : ℝ) (ht : t ≤ 0) :
      Qh ℝ ∞ (fun x => B (t, x)) U :=
    hB.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x hx => ⟨ht, hx⟩)
  have hex (t : ℝ) : ∃ g : RiemannianMetric n U,
      ∀ (x : U) (v w : Qa (𝓡 n) x), g.inner x v w = B (min t 0, x) v w := by
    apply kOj U (fun _ x => B (min t 0, x)) (fun x => B (min t 0, x))
      (sO (min t 0) (min_le_right _ _))
    · exact fun _ x hx => hsymm _ (min_le_right _ _) x hx
    · exact fun _ _ _ _ => tendsto_const_nhds
    · intro x hx
      obtain ⟨c, hc, hbound⟩ := jG (min t 0) (min_le_right _ _) x hx
      exact ⟨c, hc, Eventually.of_forall fun _ => hbound⟩
  choose g hg using hex
  have hcoeff (t : ℝ) (ht : t ≤ 0) (x : U) (v w : Qa (𝓡 n) x) :
      (g t).inner x v w = B (t, x) v w := by
    simpa only [min_eq_left ht] using hg t x v w
  refine ⟨g, ?_, hcoeff⟩
  apply evC (fun x y => by simp [Opens.chartAt_eq]) g
    (fun p => B (p.1, p.2)) ?_ hcoeff
  have hmap : Jb (𝓘(ℝ, ℝ).prod (𝓡 n))
      𝓘(ℝ, ℝ × Qb ℝ (Fin n)) ∞
      (fun p : ℝ × U => (p.1, (p.2 : Qb ℝ (Fin n)))) :=
    contMDiff_fst.prodMk_space (contMDiff_subtype_val.comp contMDiff_snd)
  exact hB.contMDiffOn.comp hmap.contMDiffOn (fun p hp => ⟨hp.1, p.2.property⟩)
private theorem lHK
    {n : ℕ} (U : Opens (Qb ℝ (Fin n)))
    (g : RiemannianMetric n U) (p x : U) :
    g.c7 (extChartAt (𝓡 n) p).symm (x : Qb ℝ (Fin n)) =
      g.inner x := by
  have hd := mfderivWithin_range_extChartAt_symm (I := 𝓡 n) (x := x)
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hd
  have hc : extChartAt (𝓡 n) p = extChartAt (𝓡 n) x := by
    simp [extChartAt, Opens.chartAt_eq]
  rw [hc]
  ext v w
  change g.inner ((extChartAt (𝓡 n) x).symm x)
    (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) x).symm x v)
    (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) x).symm x w) = g.inner x v w
  have hx : (extChartAt (𝓡 n) x).symm (x : Qb ℝ (Fin n)) = x :=
    (extChartAt (𝓡 n) x).left_inv (mem_extChartAt_source x)
  change mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) x).symm
    (x : Qb ℝ (Fin n)) = ContinuousLinearMap.id ℝ _ at hd
  rw [hd, hx]
  rfl
private theorem ioZ
    {n : ℕ} (U : Opens (Qb ℝ (Fin n)))
    (g : RiemannianMetric n U)
    (B : Qb ℝ (Fin n) →
      Qb ℝ (Fin n) →L[ℝ] Qb ℝ (Fin n) →L[ℝ] ℝ)
    (hcoeff : ∀ (x : U) v w, g.inner x v w = B x v w)
    (x : U) (v w : Qb ℝ (Fin n)) (r : ℕ) :
    iteratedFDeriv ℝ r
      (fun y => g.c7 (extChartAt (𝓡 n) x).symm y v w)
      (extChartAt (𝓡 n) x x) = iteratedFDeriv ℝ r (fun y => B y v w) x := by
  have heq : (fun y => g.c7 (extChartAt (𝓡 n) x).symm y v w)
      =ᶠ[𝓝 (x : Qb ℝ (Fin n))] (fun y => B y v w) := by
    filter_upwards [U.isOpen.mem_nhds x.property] with y hy
    rw [lHK U g x ⟨y, hy⟩]
    exact hcoeff ⟨y, hy⟩ v w
  exact (heq.iteratedFDeriv ℝ r).eq_of_nhds
end PoincareMT.RiemannianMetric
namespace PoincareMT.bY
private theorem lHL
    {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (apT : ℕ → ℝ × Qb ℝ (Fin n) →
      Qb ℝ (Fin n) →L[ℝ] Qb ℝ (Fin n) →L[ℝ] ℝ)
    (B : ℝ × Qb ℝ (Fin n) →
      Qb ℝ (Fin n) →L[ℝ] Qb ℝ (Fin n) →L[ℝ] ℝ)
    (hseq : ∀ k, Qh ℝ ∞ (apT k) (Iic 0 ×ˢ closedBall 0 ρ))
    (hB : Qh ℝ ∞ B (Iic 0 ×ˢ closedBall 0 ρ))
    {t : ℝ} (ht : t ≤ 0) {x : Qb ℝ (Fin n)} (hx : x ∈ ball 0 ρ)
    (nQ : ∀ r, Tendsto (fun k => iteratedFDerivWithin ℝ r (apT k)
      (Iic 0 ×ˢ closedBall 0 ρ) (t, x)) atTop
      (𝓝 (iteratedFDerivWithin ℝ r B (Iic 0 ×ˢ closedBall 0 ρ) (t, x))))
    (v w : Qb ℝ (Fin n)) :
    (∀ r, Tendsto (fun k => iteratedFDeriv ℝ r (fun y => apT k (t, y) v w) x) atTop
      (𝓝 (iteratedFDeriv ℝ r (fun y => B (t, y) v w) x))) ∧
    Tendsto (fun k => derivWithin (fun s => apT k (s, x) v w) (Iic 0) t) atTop
      (𝓝 (derivWithin (fun s => B (s, x) v w) (Iic 0) t)) := by
  let E := Qb ℝ (Fin n)
  let L : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ w).comp
      (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) v)
  have eSL : UniqueDiffOn ℝ (closedBall (0 : E) ρ) := by
    apply uniqueDiffOn_convex (convex_closedBall 0 ρ)
    rw [interior_closedBall (0 : E) hρ.ne']
    exact ⟨0, by simpa using hρ⟩
  have hu := (uniqueDiffOn_Iic 0).prod eSL
  have hp : (t, x) ∈ Iic 0 ×ˢ closedBall (0 : E) ρ := ⟨ht, ball_subset_closedBall hx⟩
  have hs (C : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ)
      (hC : Qh ℝ ∞ C (Iic 0 ×ˢ closedBall 0 ρ)) :
      Qh ℝ ∞ (fun z => C z v w) (Iic 0 ×ˢ closedBall 0 ρ) :=
    (hC.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  have heq (C : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ)
      (hC : Qh ℝ ∞ C (Iic 0 ×ˢ closedBall 0 ρ)) (r : ℕ) :
      iteratedFDerivWithin ℝ r (fun z => C z v w) (Iic 0 ×ˢ closedBall 0 ρ) (t, x) =
        L.compContinuousMultilinearMap
          (iteratedFDerivWithin ℝ r C (Iic 0 ×ˢ closedBall 0 ρ) (t, x)) := by
    exact L.iteratedFDerivWithin_comp_left (hC (t, x) hp) hu hp
      (WithTop.coe_le_coe.mpr (le_top : (r : ℕ∞) ≤ ⊤))
  have hj (r : ℕ) : Tendsto (fun k => iteratedFDerivWithin ℝ r
      (fun z => apT k z v w) (Iic 0 ×ˢ closedBall 0 ρ) (t, x)) atTop
      (𝓝 (iteratedFDerivWithin ℝ r (fun z => B z v w)
        (Iic 0 ×ˢ closedBall 0 ρ) (t, x))) := by
    rw [heq B hB r]
    have hpost := ((ContinuousLinearMap.compContinuousMultilinearMapL ℝ
      (fun _ : Fin r => ℝ × E) (E →L[ℝ] E →L[ℝ] ℝ) ℝ L).continuous.tendsto _).comp
        (nQ r)
    exact hpost.congr (fun k => (heq (apT k) (hseq k) r).symm)
  exact ⟨fun r => Poincare.air.piV
    hρ _ _ (fun k => hs _ (hseq k)) (hs _ hB) ht hx r (hj r),
    Poincare.air.piW hρ _ _
      (fun k => hs _ (hseq k)) (hs _ hB) ht (ball_subset_closedBall hx) (hj 1)⟩
theorem wqy
    {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (U : Opens (Qb ℝ (Fin n)))
    (hU : (U : Set (Qb ℝ (Fin n))) ⊆ ball 0 ρ)
    (aeN : ℕ → bY n U (Iic 0))
    (apT : ℕ → ℝ × Qb ℝ (Fin n) →
      Qb ℝ (Fin n) →L[ℝ] Qb ℝ (Fin n) →L[ℝ] ℝ)
    (B : ℝ × Qb ℝ (Fin n) →
      Qb ℝ (Fin n) →L[ℝ] Qb ℝ (Fin n) →L[ℝ] ℝ)
    (hseq : ∀ k, Qh ℝ ∞ (apT k) (Iic 0 ×ˢ closedBall 0 ρ))
    (hB : Qh ℝ ∞ B (Iic 0 ×ˢ closedBall 0 ρ))
    (hcoeff : ∀ k t, t ≤ 0 → ∀ (x : U) (v w : Qa (𝓡 n) x),
      ((aeN k).metric t).inner x v w = apT k (t, x) v w)
    (hsymm : ∀ t ≤ 0, ∀ x ∈ U, ∀ v w, B (t, x) v w = B (t, x) w v)
    (jG : ∀ t ≤ 0, ∀ x ∈ U, ∃ c : ℝ, 0 < c ∧
      ∀ v, c * ‖v‖ ^ 2 ≤ B (t, x) v v)
    (nQ : ∀ r K, Qp K → K ⊆ Iic 0 ×ˢ closedBall (0 : Qb ℝ (Fin n)) ρ →
      Qw
        (fun k => iteratedFDerivWithin ℝ r (apT k) (Iic 0 ×ˢ closedBall 0 ρ))
        (iteratedFDerivWithin ℝ r B (Iic 0 ×ˢ closedBall 0 ρ)) atTop K) :
    ∃ F : bY n U (Iic 0), ∀ t ≤ 0, ∀ (x : U) (v w : Qa (𝓡 n) x),
      (F.metric t).inner x v w = B (t, x) v w := by
  obtain ⟨g, hg, dTx⟩ := RiemannianMetric.pi1
    U B (hB.mono (prod_mono subset_rfl (hU.trans ball_subset_closedBall))) hsymm jG
  let D : ∀ t, aO (g t) := fun t => (g t).fFD U
  have hj (t : ℝ) (ht : t ≤ 0) (x : U) (v w : Qb ℝ (Fin n)) := by
    apply lHL hρ apT B hseq hB ht (hU x.property) ?_ v w
    intro r
    exact (nQ r {(t, (x : Qb ℝ (Fin n)))} isCompact_singleton
      (singleton_subset_iff.mpr ⟨ht, ball_subset_closedBall (hU x.property)⟩)).tendsto_at
        (mem_singleton _)
  have heq := piX aeN g D (uniqueDiffOn_Iic 0) hg
  have bVO : ∀ t ∈ Iic (0 : ℝ), ∀ (x : U) (v w : Qa (𝓡 n) x),
      Qr (fun s => (g s).inner x v w) (-2 * (D t).e4 x v w) (Iic 0) t := by
    apply heq
    · intro t ht x r _ a c
      simpa only [RiemannianMetric.ioZ U (g t)
          (fun y => B (t, y)) (dTx t ht),
        RiemannianMetric.ioZ U ((aeN _).metric t)
          (fun y => apT _ (t, y)) (hcoeff _ t ht)] using
        (hj t ht x (EuclideanSpace.basisFun (Fin n) ℝ a)
          (EuclideanSpace.basisFun (Fin n) ℝ c)).1 r
    · intro t ht x v w
      have hlim : derivWithin (fun s => (g s).inner x v w) (Iic 0) t =
          derivWithin (fun s => B (s, x) v w) (Iic 0) t :=
        derivWithin_congr (fun s hs => dTx s hs x v w) (dTx t ht x v w)
      have hsrc (k : ℕ) : derivWithin (fun s => ((aeN k).metric s).inner x v w) (Iic 0) t =
          derivWithin (fun s => apT k (s, x) v w) (Iic 0) t :=
        derivWithin_congr (fun s hs => hcoeff k s hs x v w) (hcoeff k t ht x v w)
      simpa only [hlim, hsrc] using (hj t ht x v w).2
  exact ⟨{
    metric := g
    connection := D
    interval := (aeN 0).interval
    nontrivial := (aeN 0).nontrivial
    smooth := hg
    equation := bVO }, dTx⟩
end PoincareMT.bY
end
end
section
open scoped Manifold ContDiff Bundle Topology
open Filter
namespace PoincareMT.bY
theorem zpj
    {n : ℕ} {M : Type*} [Qc M]
    [Qe (Qb ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    {J : Set ℝ} (aeN : ℕ → bY n M J)
    (g : ℝ → RiemannianMetric n M)
    (hJ : IsOpen J) (hg : RiemannianMetric.ahF g J)
    (oD : ∀ t ∈ J, ∀ x : M, ∀ r : ℕ, r ≤ 2 → ∀ a c : Fin n,
      Tendsto (fun k => iteratedFDeriv ℝ r
        (fun y => ((aeN k).metric t).c7
          (extChartAt (𝓡 n) x).symm y
          (EuclideanSpace.basisFun (Fin n) ℝ a)
          (EuclideanSpace.basisFun (Fin n) ℝ c)) (extChartAt (𝓡 n) x x)) atTop
        (𝓝 (iteratedFDeriv ℝ r
          (fun y => (g t).c7 (extChartAt (𝓡 n) x).symm y
            (EuclideanSpace.basisFun (Fin n) ℝ a)
            (EuclideanSpace.basisFun (Fin n) ℝ c)) (extChartAt (𝓡 n) x x))))
    (htime : ∀ t ∈ J, ∀ (x : M) (a b : Fin n),
      Tendsto (fun k => deriv (fun s => ((aeN k).metric s).c7
        (extChartAt (𝓡 n) x).symm (extChartAt (𝓡 n) x x)
        (EuclideanSpace.basisFun (Fin n) ℝ a)
        (EuclideanSpace.basisFun (Fin n) ℝ b)) t) atTop
        (𝓝 (deriv (fun s => (g s).c7
          (extChartAt (𝓡 n) x).symm (extChartAt (𝓡 n) x x)
          (EuclideanSpace.basisFun (Fin n) ℝ a)
          (EuclideanSpace.basisFun (Fin n) ℝ b)) t))) :
    ∃ F : bY n M J, F.metric = g := by
  let D : ∀ t, aO (g t) := fun t => ((aeN 0).connection 0).dkL (g t)
  have aI4 := fun t ht x =>
    RiemannianMetric.zpk
      (fun k => (aeN k).metric) g (fun k => (aeN k).smooth) hg hJ ht x (htime t ht x)
  exact ⟨{
    metric := g
    connection := D
    interval := (aeN 0).interval
    nontrivial := (aeN 0).nontrivial
    smooth := hg
    equation := zpl aeN g D hJ hg oD aI4 }, rfl⟩
end PoincareMT.bY
end
section
set_option maxHeartbeats 1800000
open scoped Manifold ContDiff Bundle Topology BigOperators
open Bundle Manifold Set
universe u
namespace PoincareMT.bY.Local
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qb ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem vPR
    {g : RiemannianMetric n M} (D : aO g)
    {U : Set M} (hU : IsOpen U)
    (P L X Y Z W : (x : M) → Qa (𝓡 n) x)
    (hP : Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞ (T% P) U)
    (hL : Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞ (T% L) U)
    (hX : Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞ (T% X) U)
    (hY : Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞ (T% Y) U)
    (hZ : Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞ (T% Z) U)
    (hW : Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞ (T% W) U)
    {x : M} (hx : x ∈ U) :
    let dR := fun
        (A B C E : (y : M) → Qa (𝓡 n) y) (y : M) =>
      D.connection (fun z => D.abO B C E z) y (A y) -
        D.abO
          (fun z => D.connection B z (A z)) C E y -
        D.abO B
          (fun z => D.connection C z (A z)) E y -
        D.abO B C
          (fun z => D.connection E z (A z)) y
    let ddR := fun
        (P Q A B C : (y : M) → Qa (𝓡 n) y) (y : M) =>
      D.connection (fun z => dR Q A B C z) y (P y) -
        dR (fun z => D.connection Q z (P z)) A B C y -
        dR Q (fun z => D.connection A z (P z)) B C y -
        dR Q A (fun z => D.connection B z (P z)) C y -
        dR Q A B (fun z => D.connection C z (P z)) y
    g.inner x (ddR P L X Y Z x) (W x) -
      g.inner x (ddR P Z X Y L x) (W x) =
        g.inner x (ddR P W X Y Z x) (L x) := by
  let : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qf (𝓡 n) (∞ + 1) M := by
    simpa using (inferInstance : IsManifold (𝓡 n) ∞ M)
  let : Qf (𝓡 n) (minSmoothness ℝ 2) M :=
    IsManifold.of_le (n := ∞) (by
      simpa only [minSmoothness_of_isRCLikeNormedField] using
        (ENat.LEInfty.out (m := (2 : ℕ∞ω))))
  let N := fun (A B : (y : M) → Qa (𝓡 n) y) y =>
    D.connection B y (A y)
  let R := fun (A B C : (y : M) → Qa (𝓡 n) y) y =>
    D.abO A B C y
  let K := fun (A B C E : (y : M) → Qa (𝓡 n) y) y =>
    N A (R B C E) y - R (N A B) C E y -
      R B (N A C) E y - R B C (N A E) y
  let H := fun (A B C E F : (y : M) → Qa (𝓡 n) y) y =>
    N A (K B C E F) y - K (N A B) C E F y -
      K B (N A C) E F y - K B C (N A E) F y - K B C E (N A F) y
  let T := fun (A B C E : (y : M) → Qa (𝓡 n) y) y =>
    g.inner y (R A B C y) (E y)
  let J := fun (A B C E F : (y : M) → Qa (𝓡 n) y) y =>
    g.inner y (K A B C E y) (F y)
  let d := fun (A : (y : M) → Qa (𝓡 n) y) (f : M → ℝ) y =>
    mvfderiv (𝓡 n) f y (A y)
  let S := fun A : (y : M) → Qa (𝓡 n) y =>
    Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞ (T% A) U
  have hmd (A : (y : M) → Qa (𝓡 n) y) (hA : S A)
      {y : M} (hy : y ∈ U) :
      Qk (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) (T% A) y :=
    (hA.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
  have hN (A B : (y : M) → Qa (𝓡 n) y)
      (hA : S A) (hB : S B) : S (N A B) :=
    D.baN hU A B hA hB
  have hR (A B C : (y : M) → Qa (𝓡 n) y)
      (hA : S A) (hB : S B) (hC : S C) : S (R A B C) := by
    have hbr : S (VectorField.mlieBracket (𝓡 n) A B) := by
      intro y hy
      exact ((hA.contMDiffAt (hU.mem_nhds hy)).mlieBracket_vectorField
        (hB.contMDiffAt (hU.mem_nhds hy)) (m := ⊤) (n := ⊤)
        (by simp)).contMDiffWithinAt
    exact ((hN A _ hA (hN B C hB hC)).sub_section
      (hN B _ hB (hN A C hA hC))).sub_section (hN _ C hbr hC)
  have hK (A B C E : (y : M) → Qa (𝓡 n) y)
      (hA : S A) (hB : S B) (hC : S C) (hE : S E) : S (K A B C E) :=
    (((hN A _ hA (hR B C E hB hC hE)).sub_section
      (hR _ C E (hN A B hA hB) hC hE)).sub_section
      (hR B _ E hB (hN A C hA hC) hE)).sub_section
      (hR B C _ hB hC (hN A E hA hE))
  have ikE (A B C E F : (y : M) → Qa (𝓡 n) y)
      (hA : S A) (hB : S B) (hC : S C) (hE : S E) (hF : S F) :
      Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞ (J A B C E F) U :=
    (hK A B C E hA hB hC hE).inner_bundle hF
  have ly7 (A B C E F : (y : M) → Qa (𝓡 n) y)
      (hA : S A) (hB : S B) (hC : S C) (hE : S E) (hF : S F) :
      Qk (𝓡 n) 𝓘(ℝ, ℝ) (J A B C E F) x :=
    ((ikE A B C E F hA hB hC hE hF).contMDiffAt
      (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have ly8 (A : (y : M) → Qa (𝓡 n) y) (f f' : M → ℝ)
      (heq : ∀ y ∈ U, f y = f' y) {y : M} (hy : y ∈ U) :
      d A f y = d A f' y := by
    have hg : f =ᶠ[𝓝 y] f' := Filter.eventuallyEq_of_mem (hU.mem_nhds hy) heq
    dsimp only [d, mvfderiv]
    rw [hg.mfderiv_eq (I := 𝓡 n) (I' := 𝓘(ℝ, ℝ)), hg.eq_of_nhds]
  have vP8 (A B C E : (y : M) → Qa (𝓡 n) y) (y : M) :
      T A B C E y = -T B A C E y := by
    simpa only [T, R, map_neg, neg_apply] using
      congrArg (fun v => g.inner y v (E y)) (bLa D A B C y)
  have gA4 (A B C E : (y : M) → Qa (𝓡 n) y)
      (hA : S A) (hB : S B) (hC : S C) (hE : S E)
      {y : M} (hy : y ∈ U) : T A B C E y = -T A B E C y := by
    have h := gA5 D hU A B C E hA hB hC hE hy
    rw [g.symm y (C y) (D.abO A B E y)] at h
    exact h
  have o4a (A B C E : (y : M) → Qa (𝓡 n) y)
      (hA : S A) (hB : S B) (hC : S C) {y : M} (hy : y ∈ U) :
      D.jW y (A y) (B y) (E y) (C y) = T A B C E y := by
    change g.inner y (D.curvature y (A y) (B y) (C y)) (E y) = _
    rw [bSd D hU A B C hA hB hC hy]
  have bTd (A B C E : (y : M) → Qa (𝓡 n) y)
      (hA : S A) (hB : S B) (hC : S C) (hE : S E)
      {y : M} (hy : y ∈ U) : T A B C E y = T C E A B y := by
    have h := cf3 D y (A y) (B y) (E y) (C y)
    rw [o4a A B C E hA hB hC hy,
      o4a E C B A hE hC hB hy,
      vP8 E C B A y, gA4 C E B A hC hE hB hA hy, neg_neg] at h
    exact h
  have eRm (A B C E F : (y : M) → Qa (𝓡 n) y)
      (hB : S B) (hC : S C) (hE : S E) (hF : S F)
      {y : M} (hy : y ∈ U) :
      J A B C E F y = d A (T B C E F) y -
        T (N A B) C E F y - T B (N A C) E F y -
        T B C (N A E) F y - T B C E (N A F) y := by
    dsimp only [J, K, T, d]
    rw [D.cbs A (R B C E) F (hmd _ (hR B C E hB hC hE) hy)
      (hmd F hF hy)]
    simp only [map_sub, sub_apply]
    dsimp only [N]
    ring
  have o4b (A B C E F : (y : M) → Qa (𝓡 n) y)
      (hA : S A) (hB : S B) (hC : S C) (hE : S E) (hF : S F)
      {y : M} (hy : y ∈ U) : J A B C E F y = -J A B C F E y := by
    have hd : d A (T B C E F) y = -d A (T B C F E) y := by
      calc
        _ = d A (fun z => -T B C F E z) y :=
          ly8 A _ _ (fun z hz => gA4 B C E F hB hC hE hF hz) hy
        _ = _ := by simp only [d, mvfderiv_fun_neg, neg_apply]
    rw [eRm A B C E F hB hC hE hF hy,
      eRm A B C F E hB hC hF hE hy, hd,
      gA4 (N A B) C E F (hN A B hA hB) hC hE hF hy,
      gA4 B (N A C) E F hB (hN A C hA hC) hE hF hy,
      gA4 B C (N A E) F hB hC (hN A E hA hE) hF hy,
      gA4 B C E (N A F) hB hC hE (hN A F hA hF) hy]
    ring
  have ib1 (A B C E F : (y : M) → Qa (𝓡 n) y)
      (hA : S A) (hB : S B) (hC : S C) (hE : S E) (hF : S F)
      {y : M} (hy : y ∈ U) : J A B C E F y = J A E F B C y := by
    have hd : d A (T B C E F) y = d A (T E F B C) y :=
      ly8 A _ _ (fun z hz => bTd B C E F hB hC hE hF hz) hy
    rw [eRm A B C E F hB hC hE hF hy,
      eRm A E F B C hE hF hB hC hy, hd,
      bTd (N A B) C E F (hN A B hA hB) hC hE hF hy,
      bTd B (N A C) E F hB (hN A C hA hC) hE hF hy,
      bTd B C (N A E) F hB hC (hN A E hA hE) hF hy,
      bTd B C E (N A F) hB hC hE (hN A F hA hF) hy]
    ring
  let F := fun (A B C E G : (y : M) → Qa (𝓡 n) y) y =>
    J A B C E G y - J E B C A G y - J G B C E A y
  have hF (A B C E G : (y : M) → Qa (𝓡 n) y)
      (hA : S A) (hB : S B) (hC : S C) (hE : S E) (hG : S G)
      {y : M} (hy : y ∈ U) : F A B C E G y = 0 := by
    have hb := congrArg (fun v => g.inner y v (C y))
      (o30 D hU A E G B hA hE hG hB hy)
    change g.inner y (K A E G B y + K E G A B y + K G A E B y) (C y) =
      g.inner y 0 (C y) at hb
    simp only [map_add, add_apply, map_zero, zero_apply] at hb
    change J A E G B C y + J E G A B C y + J G A E B C y = 0 at hb
    rw [ib1 A E G B C hA hE hG hB hC hy,
      ib1 E G A B C hE hG hA hB hC hy,
      ib1 G A E B C hG hA hE hB hC hy,
      o4b E B C G A hE hB hC hG hA hy,
      o4b G B C A E hG hB hC hA hE hy] at hb
    simpa only [F, sub_eq_add_neg] using hb
  have d23 (A B C E F G : (y : M) → Qa (𝓡 n) y)
      (hB : S B) (hC : S C) (hE : S E) (hF : S F) (hG : S G) :
      d A (J B C E F G) x = g.inner x (H A B C E F x) (G x) +
        J (N A B) C E F G x + J B (N A C) E F G x +
        J B C (N A E) F G x + J B C E (N A F) G x +
        J B C E F (N A G) x := by
    dsimp only [d, J, H]
    rw [D.cbs A (K B C E F) G
      (hmd _ (hK B C E F hB hC hE hF) hx) (hmd G hG hx)]
    simp only [map_sub, sub_apply]
    dsimp only [N]
    ring
  have hFD : d P (F L X Y Z W) x = 0 := by
    have heq := ly8 P (F L X Y Z W) (fun _ => 0)
      (fun y hy => hF L X Y Z W hL hX hY hZ hW hy) hx
    simpa only [d, mvfderiv_const, zero_apply] using heq
  have hj₁ := ly7 L X Y Z W hL hX hY hZ hW
  have hj₂ := ly7 Z X Y L W hZ hX hY hL hW
  have hj₃ := ly7 W X Y Z L hW hX hY hZ hL
  change mvfderiv (𝓡 n)
    (J L X Y Z W - J Z X Y L W - J W X Y Z L) x (P x) = 0 at hFD
  rw [mvfderiv_sub (hj₁.sub hj₂) hj₃, sub_apply,
    mvfderiv_sub hj₁ hj₂, sub_apply] at hFD
  change d P (J L X Y Z W) x - d P (J Z X Y L W) x -
    d P (J W X Y Z L) x = 0 at hFD
  rw [d23 P L X Y Z W hL hX hY hZ hW,
    d23 P Z X Y L W hZ hX hY hL hW,
    d23 P W X Y Z L hW hX hY hZ hL] at hFD
  have hFL := hF (N P L) X Y Z W (hN P L hP hL) hX hY hZ hW hx
  have hFX := hF L (N P X) Y Z W hL (hN P X hP hX) hY hZ hW hx
  have hFY := hF L X (N P Y) Z W hL hX (hN P Y hP hY) hZ hW hx
  have hFZ := hF L X Y (N P Z) W hL hX hY (hN P Z hP hZ) hW hx
  have hFW := hF L X Y Z (N P W) hL hX hY hZ (hN P W hP hW) hx
  dsimp only [F] at hFL hFX hFY hFZ hFW
  change g.inner x (H P L X Y Z x) (W x) - g.inner x (H P Z X Y L x) (W x) =
    g.inner x (H P W X Y Z x) (L x)
  linarith only [hFD, hFL, hFX, hFY, hFZ, hFW]
set_option maxHeartbeats 2400000 in
theorem vP9
    {g : RiemannianMetric n M} (D : aO g) (x0 : M) (k : ℕ) :
    let V := Qb ℝ (Fin n)
    let e := trivializationAt V (Qa (𝓡 n)) x0
    let E := e.localFrame (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let G := fun y : M => ContinuousLinearMap.inCoordinates V (Qa (𝓡 n))
      (V →L[ℝ] ℝ) (fun z => Qa (𝓡 n) z →L[ℝ] ℝ) x0 y x0 y (g.inner y)
    let a := fun (y : M) (i j : Fin n) => (G y).inverse (EuclideanSpace.proj j) i
    let N := fun (P Q : (y : M) → Qa (𝓡 n) y) y => D.connection Q y (P y)
    let K := arL D
    let L := fun (X : Fin (k + 3) → (y : M) → Qa (𝓡 n) y) y =>
      ∑ i, ∑ j, a y i j • K (k + 2) (Fin.cons (E i) (Fin.cons (E j) X)) y
    ∀ {x : M}, x ∈ e.baseSet →
      ∀ (P : (y : M) → Qa (𝓡 n) y)
        (X : Fin (k + 3) → (y : M) → Qa (𝓡 n) y),
      Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% P) e.baseSet →
      (∀ l, Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% (X l)) e.baseSet) →
      N P (L X) x - ∑ l, L (Function.update X l (N P (X l))) x =
        ∑ i, ∑ j, a x i j • K (k + 3) (Fin.cons P (Fin.cons (E i) (Fin.cons (E j) X))) x := by
  classical
  dsimp only
  let : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qf (𝓡 n) (∞ + 1) M := by
    simpa using (inferInstance : IsManifold (𝓡 n) ∞ M)
  let : ContMDiffMul 𝓘(ℝ, ℝ) ∞ ℝ :=
    { contMDiff_mul := by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact contDiff_mul.contMDiff }
  let V := Qb ℝ (Fin n)
  let c := chartAt V x0
  let e := trivializationAt V (Qa (𝓡 n)) x0
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let E := e.localFrame b
  let theta := e.localFrameCoeff (𝓡 n) b
  let G := fun y : M => ContinuousLinearMap.inCoordinates V (Qa (𝓡 n))
    (V →L[ℝ] ℝ) (fun z => Qa (𝓡 n) z →L[ℝ] ℝ) x0 y x0 y (g.inner y)
  let a := fun (y : M) (i j : Fin n) => (G y).inverse (EuclideanSpace.proj j) i
  let N := fun (P Q : (y : M) → Qa (𝓡 n) y) y => D.connection Q y (P y)
  let K := arL D
  let Gamma := fun y i j p => theta p y (N (E i) (E j) y)
  let d := fun (P : (y : M) → Qa (𝓡 n) y) (f : M → ℝ) y =>
    mvfderiv (𝓡 n) f y (P y)
  let S := fun W : (y : M) → Qa (𝓡 n) y =>
    Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% W) e.baseSet
  let C := fun f : M → ℝ => Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞ f e.baseSet
  have hmd (W : (y : M) → Qa (𝓡 n) y) (hW : S W)
      {y : M} (hy : y ∈ e.baseSet) :
      Qk (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) (T% W) y :=
    (hW.contMDiffAt (e.open_baseSet.mem_nhds hy)).mdifferentiableAt (by simp)
  have cs3 (f : M → ℝ) (hf : C f) {y : M} (hy : y ∈ e.baseSet) :
      Qk (𝓡 n) 𝓘(ℝ, ℝ) f y :=
    (hf.contMDiffAt (e.open_baseSet.mem_nhds hy)).mdifferentiableAt (by simp)
  have hE (i : Fin n) : S (E i) :=
    e.contMDiffOn_localFrame_baseSet (I := 𝓡 n) ∞ b i
  have hN (P Q : (y : M) → Qa (𝓡 n) y)
      (hP : S P) (hQ : S Q) : S (N P Q) :=
    D.baN e.open_baseSet P Q hP hQ
  have hK (r : ℕ) (Z : Fin (r + 3) → (y : M) → Qa (𝓡 n) y)
      (hZ : ∀ j, S (Z j)) : S (K r Z) :=
    cBg D e.open_baseSet r Z hZ
  have hcons {r : ℕ} (A : (y : M) → Qa (𝓡 n) y)
      (Z : Fin r → (y : M) → Qa (𝓡 n) y) (hA : S A) (hZ : ∀ j, S (Z j)) :
      ∀ j, S ((Fin.cons A Z : Fin (r + 1) → (y : M) → Qa (𝓡 n) y) j) := by
    intro j
    refine Fin.cases ?_ (fun l => ?_) j
    · simpa only [Fin.cons_zero] using hA
    · simpa only [Fin.cons_succ] using hZ l
  have hup {r : ℕ} (Z : Fin r → (y : M) → Qa (𝓡 n) y)
      (hZ : ∀ j, S (Z j)) (i : Fin r)
      (A : (y : M) → Qa (𝓡 n) y) (hA : S A) : ∀ j, S (Function.update Z i A j) := by
    intro j
    by_cases hji : j = i
    · subst j
      simpa only [Function.update_self] using hA
    · simpa only [Function.update_of_ne hji] using hZ j
  have ha (i j : Fin n) : C (fun y => a y i j) := by
    have hf : RiemannianMetric.ahF (fun _ : ℝ => g) univ :=
      (g.contMDiff.comp contMDiff_snd).contMDiffOn
    have hi := (bI5 hf x0).2.2
    have hs := hi.comp
      (show ContMDiffOn (𝓡 n) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
        (fun y : M => ((0 : ℝ), y)) e.baseSet from
        contMDiffOn_const.prodMk contMDiffOn_id)
      (fun y hy => ⟨mem_univ (0 : ℝ), hy⟩)
    exact (contMDiffOn_const (c := EuclideanSpace.proj i)).clm_apply
      (hs.clm_apply (contMDiffOn_const (c := EuclideanSpace.proj j)))
  have lC (f : M → ℝ) (hf : C f) {z : V} (hz : z ∈ c.target) (i : Fin n) :
      d (E i) f (c.symm z) =
        fderiv ℝ (fun w => f (c.symm w)) z (EuclideanSpace.single i 1) := by
    let x := c.symm z
    have hx : x ∈ e.baseSet := by
      simpa only [e, TangentBundle.trivializationAt_baseSet] using c.map_target hz
    have hcs : Qk 𝓘(ℝ, V) (𝓡 n) c.symm z :=
      ((contMDiffOn_chart_symm (I := 𝓡 n) (n := ∞) (x := x0)).contMDiffAt
        (c.open_target.mem_nhds hz)).mdifferentiableAt (by simp)
    have he : e.symmL ℝ x = mfderiv 𝓘(ℝ, V) (𝓡 n) c.symm z := by
      have hh := TangentBundle.symmL_trivializationAt (I := 𝓡 n) (x₀ := x0)
        (c.map_target hz)
      simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
        modelWithCornersSelf_coe_symm, Function.comp_def, id_eq, Set.range_id,
        mfderivWithin_univ] at hh
      change e.symmL ℝ x = mfderiv 𝓘(ℝ, V) (𝓡 n) c.symm (c x) at hh
      rwa [c.right_inv hz] at hh
    have hframe : E i x = e.symmL ℝ x (EuclideanSpace.single i 1) := by
      calc
        E i x = e.basisAt b hx i := e.localFrame_apply_of_mem_baseSet b hx
        _ = e.symm x (EuclideanSpace.single i 1) := by
          simp only [Trivialization.basisAt, Module.Basis.map_apply, b,
            OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
            Trivialization.linearEquivAt_symm_apply]
        _ = e.symmL ℝ x (EuclideanSpace.single i 1) := (e.symmL_apply hx _).symm
    have hfd : fderiv ℝ (fun w => f (c.symm w)) z (EuclideanSpace.single i 1) =
        mvfderiv (𝓡 n) f x (e.symmL ℝ x (EuclideanSpace.single i 1)) := by
      rw [← mfderiv_eq_fderiv]
      change mvfderiv 𝓘(ℝ, V) (f ∘ c.symm) z (EuclideanSpace.single i 1) = _
      erw [mvfderiv_comp_apply z (cs3 f hf hx) hcs (EuclideanSpace.single i 1), ← he]
      rfl
    exact (congrArg (mvfderiv (𝓡 n) f x) hframe).trans hfd.symm
  have hda {x : M} (hx : x ∈ e.baseSet) (i j k : Fin n) :
      d (E i) (fun y => a y j k) x =
        -(∑ p, (Gamma x i p j * a x p k + Gamma x i p k * a x j p)) := by
    have hxc : x ∈ c.source := by
      simpa only [e, TangentBundle.trivializationAt_baseSet] using hx
    have hh := ikF D x0 (c x) (c.map_source hxc) i j k
    have he := lC (fun y => a y j k) (ha j k) (c.map_source hxc) i
    rw [c.left_inv hxc] at hh he
    exact he.trans hh
  let coeff := fun (i : Fin n) (W : (y : M) → Qa (𝓡 n) y) y =>
    theta i y (W y)
  have hrec (W : (y : M) → Qa (𝓡 n) y)
      {y : M} (hy : y ∈ e.baseSet) : W y = ∑ i, coeff i W y • E i y :=
    e.eq_sum_localFrameCoeff_smul (I := 𝓡 n) (b := b) hy
  have hc := D.connection.isCovariantDerivativeOn (s := univ)
  have cIV {y : M} (hy : y ∈ e.baseSet)
      (W : Fin n → (y : M) → Qa (𝓡 n) y)
      (hW : ∀ i, S (W i)) (v : Qa (𝓡 n) y) :
      D.connection (fun y => ∑ i, W i y) y v = ∑ i, D.connection (W i) y v := by
    have aux (s : Finset (Fin n)) :
        D.connection (fun y => ∑ i ∈ s, W i y) y v =
          ∑ i ∈ s, D.connection (W i) y v := by
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        change D.connection 0 y v = 0
        rw [hc.zero, zero_apply]
      | @insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        change D.connection (W i + fun y => ∑ j ∈ s, W j y) y v = _
        rw [hc.add (hmd _ (hW i) hy)
          (MDifferentiableAt.sum_section fun j _ => hmd _ (hW j) hy), add_apply, ih]
    exact aux Finset.univ
  let GP := fun (P : (y : M) → Qa (𝓡 n) y) y i p => coeff p (N P (E i)) y
  have hGP {x : M} (hx : x ∈ e.baseSet)
      (P : (y : M) → Qa (𝓡 n) y) (i p : Fin n) :
      GP P x i p = ∑ k, coeff k P x * Gamma x k i p := by
    have hh := congrArg (fun v => theta p x (D.connection (E i) x v)) (hrec P hx)
    simpa only [GP, coeff, N, Gamma, map_sum, map_smul, smul_eq_mul] using hh
  have hdir {x : M} (hx : x ∈ e.baseSet)
      (P : (y : M) → Qa (𝓡 n) y) (f : M → ℝ) :
      d P f x = ∑ k, coeff k P x * d (E k) f x := by
    have hh := congrArg (mvfderiv (𝓡 n) f x) (hrec P hx)
    simpa only [d, map_sum, map_smul, smul_eq_mul] using hh
  have jHh {x : M} (hx : x ∈ e.baseSet)
      (P : (y : M) → Qa (𝓡 n) y) (i j : Fin n) :
      d P (fun y => a y i j) x =
        -(∑ p, (GP P x p i * a x p j + GP P x p j * a x i p)) := by
    rw [hdir hx P]
    simp_rw [hda hx, hGP hx P]
    simp only [mul_neg, Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul,
      mul_add, Finset.sum_add_distrib]
    congr 1
    congr 1
    all_goals
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro k _
      ring
  let Tr := fun (T : ((y : M) → Qa (𝓡 n) y) →
      ((y : M) → Qa (𝓡 n) y) → (y : M) → Qa (𝓡 n) y) y =>
    ∑ i, ∑ j, a y i j • T (E i) (E j) y
  have htrace {x : M} (hx : x ∈ e.baseSet)
      (P : (y : M) → Qa (𝓡 n) y)
      (T : ((y : M) → Qa (𝓡 n) y) →
        ((y : M) → Qa (𝓡 n) y) → (y : M) → Qa (𝓡 n) y)
      (hT : ∀ i j, S (T (E i) (E j)))
      (hL : ∀ i j, T (N P (E i)) (E j) x = ∑ p, GP P x i p • T (E p) (E j) x)
      (hR : ∀ i j, T (E i) (N P (E j)) x = ∑ p, GP P x j p • T (E i) (E p) x) :
      N P (Tr T) x = ∑ i, ∑ j, a x i j •
        (N P (T (E i) (E j)) x - T (N P (E i)) (E j) x - T (E i) (N P (E j)) x) := by
    have hd : N P (Tr T) x = ∑ i, ∑ j,
        (a x i j • N P (T (E i) (E j)) x +
          d P (fun y => a y i j) x • T (E i) (E j) x) := by
      dsimp only [N, Tr]
      rw [cIV hx (fun i y => ∑ j, a y i j • T (E i) (E j) y)
        (fun i => ContMDiffOn.sum_section fun j _ => (ha i j).smul_section (hT i j)) (P x)]
      apply Finset.sum_congr rfl
      intro i _
      rw [cIV hx (fun j y => a y i j • T (E i) (E j) y)
        (fun j => (ha i j).smul_section (hT i j)) (P x)]
      apply Finset.sum_congr rfl
      intro j _
      simpa only [d, Pi.smul_def', add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply] using
        congrArg (fun L => L (P x)) (hc.leibniz (hmd _ (hT i j) hx) (cs3 _ (ha i j) hx))
    have hneg : (∑ i, ∑ j, d P (fun y => a y i j) x • T (E i) (E j) x) =
        -((∑ i, ∑ j, a x i j • T (N P (E i)) (E j) x) +
          ∑ i, ∑ j, a x i j • T (E i) (N P (E j)) x) := by
      simp_rw [jHh hx P, hL, hR]
      simp only [neg_smul, Finset.sum_neg_distrib, Finset.sum_smul, add_smul,
        Finset.smul_sum, Finset.sum_add_distrib, mul_smul]
      congr 1
      congr 1
      · calc
          _ = ∑ j, ∑ i, ∑ p, GP P x p i • a x p j • T (E i) (E j) x :=
            Finset.sum_comm
          _ = ∑ j, ∑ p, ∑ i, GP P x p i • a x p j • T (E i) (E j) x := by
            apply Finset.sum_congr rfl
            intro j _
            exact Finset.sum_comm
          _ = ∑ p, ∑ j, ∑ i, GP P x p i • a x p j • T (E i) (E j) x :=
            Finset.sum_comm
          _ = _ := by
            apply Finset.sum_congr rfl
            intro p _
            apply Finset.sum_congr rfl
            intro j _
            apply Finset.sum_congr rfl
            intro i _
            exact smul_comm _ _ _
      · apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro p _
        apply Finset.sum_congr rfl
        intro j _
        exact smul_comm _ _ _
    rw [hd]
    simp only [Finset.sum_add_distrib]
    rw [hneg]
    simp only [smul_sub, Finset.sum_sub_distrib]
    module
  intro x hx P X hP hX
  let L := fun (Z : Fin (k + 3) → (y : M) → Qa (𝓡 n) y) =>
    Tr (fun A B => K (k + 2) (Fin.cons A (Fin.cons B Z)))
  change N P (L X) x - ∑ l, L (Function.update X l (N P (X l))) x =
    ∑ i, ∑ j, a x i j • K (k + 3) (Fin.cons P (Fin.cons (E i) (Fin.cons (E j) X))) x
  have aFt (r : ℕ) (Z : Fin (r + 3) → (y : M) → Qa (𝓡 n) y)
      (hZ : ∀ j, S (Z j)) (l : Fin (r + 3))
      (A : (y : M) → Qa (𝓡 n) y) (hA : S A) :
      K r (Function.update Z l A) x =
        ∑ p, coeff p A x • K r (Function.update Z l (E p)) x := by
    obtain ⟨T, hT⟩ := cR1 D r x
    have hev (W : (y : M) → Qa (𝓡 n) y) (hW : S W) :
        K r (Function.update Z l W) x =
          T (Function.update (fun j => Z j x) l (W x)) := by
      change arL D r (Function.update Z l W) x = _
      rw [← hT e.open_baseSet _ (hup Z hZ l W hW) hx]
      congr 1
      funext j
      by_cases hjl : j = l
      · subst j
        simp only [Function.update_self]
      · simp only [Function.update_of_ne hjl]
    rw [hev A hA, hrec A hx, T.map_update_sum]
    simp only [T.map_update_smul]
    exact Finset.sum_congr rfl fun p _ => congrArg (fun v => coeff p A x • v) (hev (E p) (hE p)).symm
  have hleft (i j : Fin n) :
      K (k + 2) (Fin.cons (N P (E i)) (Fin.cons (E j) X)) x =
        ∑ p, GP P x i p • K (k + 2) (Fin.cons (E p) (Fin.cons (E j) X)) x := by
    simpa only [Fin.update_cons_zero] using aFt (k + 2)
      (Fin.cons (E i) (Fin.cons (E j) X)) (hcons _ _ (hE i) (hcons _ _ (hE j) hX))
      0 (N P (E i)) (hN P (E i) hP (hE i))
  have hright (i j : Fin n) :
      K (k + 2) (Fin.cons (E i) (Fin.cons (N P (E j)) X)) x =
        ∑ p, GP P x j p • K (k + 2) (Fin.cons (E i) (Fin.cons (E p) X)) x := by
    simpa only [← Fin.cons_update, Fin.update_cons_zero] using aFt (k + 2)
      (Fin.cons (E i) (Fin.cons (E j) X)) (hcons _ _ (hE i) (hcons _ _ (hE j) hX))
      (0 : Fin (k + 4)).succ (N P (E j)) (hN P (E j) hP (hE j))
  have hbase := htrace hx P (fun A B => K (k + 2) (Fin.cons A (Fin.cons B X)))
    (fun i j => hK (k + 2) _ (hcons _ _ (hE i) (hcons _ _ (hE j) hX)))
    hleft hright
  have hstep (r : ℕ) (A : (y : M) → Qa (𝓡 n) y)
      (Z : Fin (r + 3) → (y : M) → Qa (𝓡 n) y) :
      K (r + 1) (Fin.cons A Z) x = N A (K r Z) x -
        ∑ l, K r (Function.update Z l (N A (Z l))) x := by
    rfl
  have hsucc (i j : Fin n) :
      K (k + 3) (Fin.cons P (Fin.cons (E i) (Fin.cons (E j) X))) x =
        N P (K (k + 2) (Fin.cons (E i) (Fin.cons (E j) X))) x -
        K (k + 2) (Fin.cons (N P (E i)) (Fin.cons (E j) X)) x -
        K (k + 2) (Fin.cons (E i) (Fin.cons (N P (E j)) X)) x -
        ∑ l, K (k + 2) (Fin.cons (E i) (Fin.cons (E j)
          (Function.update X l (N P (X l))))) x := by
    rw [hstep (k + 2) P (Fin.cons (E i) (Fin.cons (E j) X))]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.update_cons_zero, ← Fin.cons_update]
    abel
  have hsum :
      (∑ l, L (Function.update X l (N P (X l))) x) =
        ∑ i, ∑ j, ∑ l, a x i j • K (k + 2)
          (Fin.cons (E i) (Fin.cons (E j) (Function.update X l (N P (X l))))) x := by
    dsimp only [L, Tr]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_comm
  rw [hsum]
  change N P (Tr (fun A B => K (k + 2) (Fin.cons A (Fin.cons B X)))) x - _ = _
  rw [hbase]
  simp only [hsucc, smul_sub, Finset.smul_sum, Finset.sum_sub_distrib]
set_option maxHeartbeats 2400000 in
theorem vQa
    {J : Set ℝ} (F : bY n M J) {t : ℝ} (ht : t ∈ interior J)
    (x0 : M) (k : ℕ) :
    letI : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
      ⟨(F.metric 0).toRiemannianMetric⟩
    let V := Qb ℝ (Fin n)
    let e := trivializationAt V (Qa (𝓡 n)) x0
    let E := e.localFrame (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let G := fun y : M => ContinuousLinearMap.inCoordinates V (Qa (𝓡 n))
      (V →L[ℝ] ℝ) (fun z => Qa (𝓡 n) z →L[ℝ] ℝ) x0 y x0 y ((F.metric t).inner y)
    let a := fun (y : M) (i j : Fin n) => (G y).inverse (EuclideanSpace.proj j) i
    let N := fun (P Q : (y : M) → Qa (𝓡 n) y) y =>
      (F.connection t).connection Q y (P y)
    let R := fun (P Q Z : (y : M) → Qa (𝓡 n) y) y =>
      (F.connection t).abO P Q Z y
    let K := fun s => arL (F.connection s)
    let bAJ := fun r (Z : Fin (r + 3) → (y : M) → Qa (𝓡 n) y) y =>
      deriv (fun s => K s r Z y) t
    let L := fun r (Z : Fin (r + 3) → (y : M) → Qa (𝓡 n) y) y =>
      ∑ i, ∑ j, a y i j • K t (r + 2) (Fin.cons (E i) (Fin.cons (E j) Z)) y
    let Err := fun r Z y => bAJ r Z y - L r Z y
    let B := fun (P Q : (y : M) → Qa (𝓡 n) y) y =>
      deriv (fun s => (F.connection s).connection Q y (P y)) t
    let Co := fun (P A C : (y : M) → Qa (𝓡 n) y)
      (X : Fin (k + 3) → (y : M) → Qa (𝓡 n) y) y =>
      R P A (K t (k + 1) (Fin.cons C X)) y -
      K t (k + 1) (Fin.cons (R P A C) X) y -
      (∑ l, K t (k + 1) (Fin.cons C (Function.update X l (R P A (X l)))) y) +
      K t 1 ![A, P, C, K t k X] y +
      R P C (K t (k + 1) (Fin.cons A X)) y -
      (∑ l, K t (k + 1) (Fin.cons A (Function.update X l (R P C (X l)))) y) -
      ∑ l, K t k (Function.update X l (K t 1 ![A, P, C, X l])) y
    ∀ {x : M}, x ∈ e.baseSet →
      ∀ (P : (y : M) → Qa (𝓡 n) y)
        (X : Fin (k + 3) → (y : M) → Qa (𝓡 n) y),
      Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% P) e.baseSet →
      (∀ l, Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% (X l)) e.baseSet) →
      Err (k + 1) (Fin.cons P X) x =
        N P (Err k X) x - (∑ l, Err k (Function.update X l (N P (X l))) x) +
        B P (K t k X) x - (∑ l, K t k (Function.update X l (B P (X l))) x) +
        ∑ i, ∑ j, a x i j • Co P (E i) (E j) X x := by
  classical
  let : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
    ⟨(F.metric 0).toRiemannianMetric⟩
  dsimp only
  let V := Qb ℝ (Fin n)
  let e := trivializationAt V (Qa (𝓡 n)) x0
  let E := e.localFrame (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let G := fun y : M => ContinuousLinearMap.inCoordinates V (Qa (𝓡 n))
    (V →L[ℝ] ℝ) (fun z => Qa (𝓡 n) z →L[ℝ] ℝ) x0 y x0 y ((F.metric t).inner y)
  let a := fun (y : M) (i j : Fin n) => (G y).inverse (EuclideanSpace.proj j) i
  let N := fun (P Q : (y : M) → Qa (𝓡 n) y) y =>
    (F.connection t).connection Q y (P y)
  let R := fun (P Q Z : (y : M) → Qa (𝓡 n) y) y =>
    (F.connection t).abO P Q Z y
  let K := fun s => arL (F.connection s)
  let bAJ := fun r (Z : Fin (r + 3) → (y : M) → Qa (𝓡 n) y) y =>
    deriv (fun s => K s r Z y) t
  let L := fun r (Z : Fin (r + 3) → (y : M) → Qa (𝓡 n) y) y =>
    ∑ i, ∑ j, a y i j • K t (r + 2) (Fin.cons (E i) (Fin.cons (E j) Z)) y
  let Err := fun r Z y => bAJ r Z y - L r Z y
  let B := fun (P Q : (y : M) → Qa (𝓡 n) y) y =>
    deriv (fun s => (F.connection s).connection Q y (P y)) t
  let Co := fun (P A C : (y : M) → Qa (𝓡 n) y)
    (X : Fin (k + 3) → (y : M) → Qa (𝓡 n) y) y =>
    R P A (K t (k + 1) (Fin.cons C X)) y -
    K t (k + 1) (Fin.cons (R P A C) X) y -
    (∑ l, K t (k + 1) (Fin.cons C (Function.update X l (R P A (X l)))) y) +
    K t 1 ![A, P, C, K t k X] y +
    R P C (K t (k + 1) (Fin.cons A X)) y -
    (∑ l, K t (k + 1) (Fin.cons A (Function.update X l (R P C (X l)))) y) -
    ∑ l, K t k (Function.update X l (K t 1 ![A, P, C, X l])) y
  intro x hx P X hP hX
  change Err (k + 1) (Fin.cons P X) x =
    N P (Err k X) x - (∑ l, Err k (Function.update X l (N P (X l))) x) +
    B P (K t k X) x - (∑ l, K t k (Function.update X l (B P (X l))) x) +
    ∑ i, ∑ j, a x i j • Co P (E i) (E j) X x
  let S := fun Q : (y : M) → Qa (𝓡 n) y =>
    Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% Q) e.baseSet
  have hE (i : Fin n) : S (E i) :=
    e.contMDiffOn_localFrame_baseSet (I := 𝓡 n) ∞ _ i
  have hcons {r : ℕ} (A : (y : M) → Qa (𝓡 n) y)
      (Z : Fin r → (y : M) → Qa (𝓡 n) y) (hA : S A) (hZ : ∀ l, S (Z l)) :
      ∀ l, S ((Fin.cons A Z : Fin (r + 1) → (y : M) → Qa (𝓡 n) y) l) := by
    intro l
    refine Fin.cases ?_ (fun j => ?_) l
    · simpa only [Fin.cons_zero] using hA
    · simpa only [Fin.cons_succ] using hZ j
  have hco (i j : Fin n) :
      K t (k + 3) (Fin.cons P (Fin.cons (E i) (Fin.cons (E j) X))) x -
        K t (k + 3) (Fin.cons (E i) (Fin.cons (E j) (Fin.cons P X))) x =
        Co P (E i) (E j) X x := by
    have ho := o4c
      (F.connection t) e.open_baseSet (k + 1) P (E i) (Fin.cons (E j) X)
      hP (hE i) (hcons _ _ (hE j) hX) hx
    have hi := vQb
      (F.connection t) e.open_baseSet k (E i) P (E j) X (hE i) hP (hE j) hX hx
    rw [Fin.sum_univ_succ] at ho
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.update_cons_zero, ← Fin.cons_update] at ho
    dsimp only [Co, R, K]
    linear_combination (norm := module) ho + hi
  have htrace := vP9
    (F.connection t) x0 k hx P X hP hX
  change N P (L k X) x - (∑ l, L k (Function.update X l (N P (X l))) x) =
    ∑ i, ∑ j, a x i j • K t (k + 3)
      (Fin.cons P (Fin.cons (E i) (Fin.cons (E j) X))) x at htrace
  have vQc :
      (∑ i, ∑ j, a x i j • K t (k + 3)
        (Fin.cons P (Fin.cons (E i) (Fin.cons (E j) X))) x) -
      L (k + 1) (Fin.cons P X) x = ∑ i, ∑ j, a x i j • Co P (E i) (E j) X x := by
    dsimp only [L]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← smul_sub, hco]
  have htime := (vP6 F ht e.open_baseSet
    k P X hP hX hx).deriv
  change bAJ (k + 1) (Fin.cons P X) x =
    (N P (bAJ k X) x - ∑ l, bAJ k (Function.update X l (N P (X l))) x) +
    B P (K t k X) x - ∑ l, K t k (Function.update X l (B P (X l))) x at htime
  have aFr : S (bAJ k X) := by
    have hf := fQ1
      F.smooth F.connection e.open_baseSet k (fun l _ => X l)
      (fun l => (hX l).comp contMDiffOn_snd (fun _ hp => hp.2))
    exact (c1C (F.metric 0) e.open_baseSet
      (fun s y => K s k X y) hf ht).2
  have ha (i j : Fin n) :
      Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => a y i j) e.baseSet := by
    have hi := (bI5 F.smooth x0).2.2
    have hs := hi.comp
      (show ContMDiffOn (𝓡 n) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
        (fun y : M => (t, y)) e.baseSet from contMDiffOn_const.prodMk contMDiffOn_id)
      (fun y hy => ⟨interior_subset ht, hy⟩)
    exact (contMDiffOn_const (c := EuclideanSpace.proj i)).clm_apply
      (hs.clm_apply (contMDiffOn_const (c := EuclideanSpace.proj j)))
  have hL : S (L k X) := by
    apply ContMDiffOn.sum_section
    intro i _
    apply ContMDiffOn.sum_section
    intro j _
    exact (ha i j).smul_section
      (cBg (F.connection t)
        e.open_baseSet (k + 2) _ (hcons _ _ (hE i) (hcons _ _ (hE j) hX)))
  have hmd (Q : (y : M) → Qa (𝓡 n) y) (hQ : S Q) :
      Qk (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) (T% Q) x :=
    (hQ.contMDiffAt (e.open_baseSet.mem_nhds hx)).mdifferentiableAt (by simp)
  have vQd : N P (Err k X) x = N P (bAJ k X) x - N P (L k X) x := by
    have hc := (F.connection t).connection.isCovariantDerivativeOn (s := univ)
    have heq := congrArg (fun f => f (P x))
      (hc.add (hmd _ (aFr.sub_section hL)) (hmd _ hL))
    rw [sub_add_cancel] at heq
    exact eq_sub_iff_add_eq.mpr heq.symm
  rw [vQd]
  dsimp only [Err]
  simp only [Finset.sum_sub_distrib]
  linear_combination (norm := module) htime + htrace + vQc
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 800000 in
theorem vPu
    {J : Set ℝ} (F : bY n M J) {t : ℝ} (ht : t ∈ interior J)
    (x0 : M) (k : ℕ) :
    letI : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
      ⟨(F.metric 0).toRiemannianMetric⟩
    let g := F.metric t
    let D := F.connection t
    let V := Qb ℝ (Fin n)
    let e := trivializationAt V (Qa (𝓡 n)) x0
    let E := e.localFrame (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let G := fun y : M => ContinuousLinearMap.inCoordinates V (Qa (𝓡 n))
      (V →L[ℝ] ℝ) (fun z => Qa (𝓡 n) z →L[ℝ] ℝ)
      x0 y x0 y (g.inner y)
    let a := fun (y : M) (i j : Fin n) => (G y).inverse (EuclideanSpace.proj j) i
    let N := fun (P Q : (y : M) → Qa (𝓡 n) y) y =>
      D.connection Q y (P y)
    let R := fun (P Q Z : (y : M) → Qa (𝓡 n) y) y =>
      D.abO P Q Z y
    let K := fun s => arL (F.connection s)
    let bAJ := fun r (Z : Fin (r + 3) → (y : M) → Qa (𝓡 n) y) y =>
      deriv (fun s => K s r Z y) t
    let L := fun r (Z : Fin (r + 3) → (y : M) → Qa (𝓡 n) y) y =>
      ∑ i, ∑ j, a y i j • K t (r + 2) (Fin.cons (E i) (Fin.cons (E j) Z)) y
    let Err := fun r Z y => bAJ r Z y - L r Z y
    let b1H := fun r (Z : Fin (r + 4) → (y : M) → Qa (𝓡 n) y) y =>
      g.inner y (Err r (Fin.init Z) y) (Z (Fin.last (r + 3)) y)
    let B := fun (P Q : (y : M) → Qa (𝓡 n) y) y =>
      deriv (fun s => (F.connection s).connection Q y (P y)) t
    let Co := fun (P A C : (y : M) → Qa (𝓡 n) y)
      (Y : Fin (k + 3) → (y : M) → Qa (𝓡 n) y) y =>
      R P A (K t (k + 1) (Fin.cons C Y)) y -
      K t (k + 1) (Fin.cons (R P A C) Y) y -
      (∑ l, K t (k + 1) (Fin.cons C (Function.update Y l (R P A (Y l)))) y) +
      K t 1 ![A, P, C, K t k Y] y +
      R P C (K t (k + 1) (Fin.cons A Y)) y -
      (∑ l, K t (k + 1) (Fin.cons A (Function.update Y l (R P C (Y l)))) y) -
      ∑ l, K t k (Function.update Y l (K t 1 ![A, P, C, Y l])) y
    let ikG := fun P (Y : Fin (k + 3) → (y : M) → Qa (𝓡 n) y) y =>
      B P (K t k Y) y - (∑ l, K t k (Function.update Y l (B P (Y l))) y) +
      ∑ i, ∑ j, a y i j • Co P (E i) (E j) Y y
    ∀ {x : M}, x ∈ e.baseSet →
      ∀ (P : (y : M) → Qa (𝓡 n) y)
        (X : Fin (k + 4) → (y : M) → Qa (𝓡 n) y),
      Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% P) e.baseSet →
      (∀ l, Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% (X l)) e.baseSet) →
      b1H (k + 1) (Fin.cons P X) x =
        mvfderiv (𝓡 n) (b1H k X) x (P x) -
          (∑ l, b1H k (Function.update X l (N P (X l))) x) +
        g.inner x (ikG P (Fin.init X) x) (X (Fin.last (k + 3)) x) := by
  classical
  let : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
    ⟨(F.metric 0).toRiemannianMetric⟩
  dsimp only
  let g := F.metric t
  let D := F.connection t
  let V := Qb ℝ (Fin n)
  let e := trivializationAt V (Qa (𝓡 n)) x0
  let E := e.localFrame (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let G := fun y : M => ContinuousLinearMap.inCoordinates V (Qa (𝓡 n))
    (V →L[ℝ] ℝ) (fun z => Qa (𝓡 n) z →L[ℝ] ℝ)
    x0 y x0 y (g.inner y)
  let a := fun (y : M) (i j : Fin n) => (G y).inverse (EuclideanSpace.proj j) i
  let N := fun (P Q : (y : M) → Qa (𝓡 n) y) y =>
    D.connection Q y (P y)
  let R := fun (P Q Z : (y : M) → Qa (𝓡 n) y) y =>
    D.abO P Q Z y
  let K := fun s => arL (F.connection s)
  let bAJ := fun r (Z : Fin (r + 3) → (y : M) → Qa (𝓡 n) y) y =>
    deriv (fun s => K s r Z y) t
  let L := fun r (Z : Fin (r + 3) → (y : M) → Qa (𝓡 n) y) y =>
    ∑ i, ∑ j, a y i j • K t (r + 2) (Fin.cons (E i) (Fin.cons (E j) Z)) y
  let Err := fun r Z y => bAJ r Z y - L r Z y
  let b1H := fun r (Z : Fin (r + 4) → (y : M) → Qa (𝓡 n) y) y =>
    g.inner y (Err r (Fin.init Z) y) (Z (Fin.last (r + 3)) y)
  let B := fun (P Q : (y : M) → Qa (𝓡 n) y) y =>
    deriv (fun s => (F.connection s).connection Q y (P y)) t
  let Co := fun (P A C : (y : M) → Qa (𝓡 n) y)
    (Y : Fin (k + 3) → (y : M) → Qa (𝓡 n) y) y =>
    R P A (K t (k + 1) (Fin.cons C Y)) y -
    K t (k + 1) (Fin.cons (R P A C) Y) y -
    (∑ l, K t (k + 1) (Fin.cons C (Function.update Y l (R P A (Y l)))) y) +
    K t 1 ![A, P, C, K t k Y] y +
    R P C (K t (k + 1) (Fin.cons A Y)) y -
    (∑ l, K t (k + 1) (Fin.cons A (Function.update Y l (R P C (Y l)))) y) -
    ∑ l, K t k (Function.update Y l (K t 1 ![A, P, C, Y l])) y
  let ikG := fun P (Y : Fin (k + 3) → (y : M) → Qa (𝓡 n) y) y =>
    B P (K t k Y) y - (∑ l, K t k (Function.update Y l (B P (Y l))) y) +
    ∑ i, ∑ j, a y i j • Co P (E i) (E j) Y y
  intro x hx P X hP hX
  let Y := Fin.init X
  let z := X (Fin.last (k + 3))
  let S := fun Q : (y : M) → Qa (𝓡 n) y =>
    Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% Q) e.baseSet
  have hE (i : Fin n) : S (E i) :=
    e.contMDiffOn_localFrame_baseSet (I := 𝓡 n) ∞ _ i
  have hY (j : Fin (k + 3)) : S (Y j) := hX j.castSucc
  have hcons {r : ℕ} (A : (y : M) → Qa (𝓡 n) y)
      (Z : Fin r → (y : M) → Qa (𝓡 n) y) (hA : S A) (hZ : ∀ j, S (Z j)) :
      ∀ j, S ((Fin.cons A Z : Fin (r + 1) → (y : M) → Qa (𝓡 n) y) j) := by
    intro j
    refine Fin.cases ?_ (fun l => ?_) j
    · simpa only [Fin.cons_zero] using hA
    · simpa only [Fin.cons_succ] using hZ l
  have aFr : S (bAJ k Y) := by
    have hf := fQ1
      F.smooth F.connection e.open_baseSet k (fun j _ => Y j)
      (fun j => (hY j).comp contMDiffOn_snd (fun _ hp => hp.2))
    exact (c1C (F.metric 0) e.open_baseSet
      (fun s y => K s k Y y) hf ht).2
  have ha (i j : Fin n) :
      Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => a y i j) e.baseSet := by
    have hi := (bI5 F.smooth x0).2.2
    have hs := hi.comp
      (show ContMDiffOn (𝓡 n) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
        (fun y : M => (t, y)) e.baseSet from contMDiffOn_const.prodMk contMDiffOn_id)
      (fun y hy => ⟨interior_subset ht, hy⟩)
    exact (contMDiffOn_const (c := EuclideanSpace.proj i)).clm_apply
      (hs.clm_apply (contMDiffOn_const (c := EuclideanSpace.proj j)))
  have hL : S (L k Y) := by
    apply ContMDiffOn.sum_section
    intro i _
    apply ContMDiffOn.sum_section
    intro j _
    exact (ha i j).smul_section
      (cBg (F.connection t)
        e.open_baseSet (k + 2) _ (hcons _ _ (hE i) (hcons _ _ (hE j) hY)))
  have vQe : S (Err k Y) := aFr.sub_section hL
  have hmd (Q : (y : M) → Qa (𝓡 n) y) (hQ : S Q) :
      Qk (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) (T% Q) x :=
    (hQ.contMDiffAt (e.open_baseSet.mem_nhds hx)).mdifferentiableAt (by simp)
  have hd := D.cbs P (Err k Y) z
    (hmd _ vQe) (hmd _ (hX (Fin.last (k + 3))))
  change mvfderiv (𝓡 n) (b1H k X) x (P x) =
    g.inner x (N P (Err k Y) x) (z x) + g.inner x (Err k Y x) (N P z x) at hd
  have hv := vQa F ht x0 k hx P Y hP hY
  change Err (k + 1) (Fin.cons P Y) x =
    N P (Err k Y) x - (∑ l, Err k (Function.update Y l (N P (Y l))) x) +
    B P (K t k Y) x - (∑ l, K t k (Function.update Y l (B P (Y l))) x) +
    ∑ i, ∑ j, a x i j • Co P (E i) (E j) Y x at hv
  have hv' : Err (k + 1) (Fin.cons P Y) x =
      (N P (Err k Y) x - (∑ l, Err k (Function.update Y l (N P (Y l))) x)) +
        ikG P Y x := by
    dsimp only [ikG]
    linear_combination (norm := module) hv
  have hcast (j : Fin (k + 3)) :
      b1H k (Function.update X j.castSucc (N P (X j.castSucc))) x =
        g.inner x (Err k (Function.update Y j (N P (Y j))) x) (z x) := by
    dsimp only [b1H]
    rw [Fin.init_update_castSucc, Function.update_of_ne (Fin.castSucc_ne_last j).symm]
    rfl
  have hlast : b1H k (Function.update X (Fin.last (k + 3)) (N P z)) x =
      g.inner x (Err k Y x) (N P z x) := by
    dsimp only [b1H]
    rw [Fin.init_update_last, Function.update_self]
  have hsum : (∑ l, b1H k (Function.update X l (N P (X l))) x) =
      (∑ j, g.inner x (Err k (Function.update Y j (N P (Y j))) x) (z x)) +
        g.inner x (Err k Y x) (N P z x) := by
    rw [Fin.sum_univ_castSucc, hlast]
    simp only [hcast]
  have oC : Fin.init (Fin.cons (α := fun _ : Fin (k + 5) =>
      (y : M) → Qa (𝓡 n) y) P X) =
      Fin.cons (α := fun _ : Fin (k + 4) => (y : M) → Qa (𝓡 n) y)
        P (Fin.init X) := by
    funext j
    refine Fin.cases ?_ (fun l => ?_) j
    · rfl
    · simp only [Fin.init, Fin.castSucc_succ, Fin.cons_succ]
  have hnext : b1H (k + 1) (Fin.cons P X) x =
      g.inner x (Err (k + 1) (Fin.cons P Y) x) (z x) := by
    simp only [b1H, oC, Fin.cons_last]
    rfl
  change b1H (k + 1) (Fin.cons P X) x =
    mvfderiv (𝓡 n) (b1H k X) x (P x) -
      (∑ l, b1H k (Function.update X l (N P (X l))) x) +
    g.inner x (ikG P Y x) (z x)
  rw [hnext, hv', hsum, hd]
  simp only [map_add, map_sub, map_sum, add_apply, sub_apply, sum_apply]
  ring
end PoincareMT.bY.Local
end
section
set_option maxHeartbeats 2400000
open scoped Manifold ContDiff Bundle Topology BigOperators
open Set
universe u
namespace PoincareMT.bY.Local
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qb ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem o3V
    {J : Set ℝ} (F : bY n M J) {t : ℝ} (ht : t ∈ interior J)
    {U : Set M} (hU : IsOpen U)
    (X Y Z W : (x : M) → Qa (𝓡 n) x)
    (hX : Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞ (T% X) U)
    (hY : Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞ (T% Y) U)
    (hZ : Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞ (T% Z) U)
    (hW : Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞ (T% W) U)
    {x : M} (hx : x ∈ U) :
    letI : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
      ⟨(F.metric 0).toRiemannianMetric⟩
    let D := F.connection t
    let a4r := fun
        (A B C : (y : M) → Qa (𝓡 n) y) (y : M) =>
      mvfderiv (𝓡 n) (fun z => D.e4 z (B z) (C z)) y (A y) -
        D.e4 y (D.connection B y (A y)) (C y) -
        D.e4 y (B y) (D.connection C y (A y))
    let bPF := fun
        (A B C E : (y : M) → Qa (𝓡 n) y) (y : M) =>
      mvfderiv (𝓡 n) (a4r B C E) y (A y) -
        a4r (fun z => D.connection B z (A z)) C E y -
        a4r B (fun z => D.connection C z (A z)) E y -
        a4r B C (fun z => D.connection E z (A z)) y
    let V := fun s => (F.connection s).curvature x (X x) (Y x) (Z x)
    Qj V (deriv V t) t ∧
      (F.metric t).inner x (deriv V t) (W x) =
        -bPF X Y Z W x - bPF X Z Y W x + bPF X W Y Z x +
          bPF Y X Z W x + bPF Y Z X W x - bPF Y W X Z x := by
  let : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
    ⟨(F.metric 0).toRiemannianMetric⟩
  let D := F.connection t
  let g := F.metric t
  let a4r := fun (A B C : (y : M) → Qa (𝓡 n) y) (y : M) =>
    mvfderiv (𝓡 n) (fun z => D.e4 z (B z) (C z)) y (A y) -
      D.e4 y (D.connection B y (A y)) (C y) -
      D.e4 y (B y) (D.connection C y (A y))
  classical
  let : Qf (𝓡 n) (∞ + 1) M := by
    simpa using (inferInstance : IsManifold (𝓡 n) ∞ M)
  let : Qf (𝓡 n) (minSmoothness ℝ 2) M :=
    IsManifold.of_le (n := ∞) (by
      simpa only [minSmoothness_of_isRCLikeNormedField] using
        (ENat.LEInfty.out (m := (2 : ℕ∞ω))))
  let S := fun (V : Set M)
      (A : (y : M) → Qa (𝓡 n) y) =>
    Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞ (T% A) V
  let N := fun (A B : (y : M) → Qa (𝓡 n) y) (y : M) =>
    D.connection B y (A y)
  let Br := VectorField.mlieBracket (𝓡 n) (M := M)
  let Rf := fun (A B C : (y : M) → Qa (𝓡 n) y) (y : M) =>
    D.abO A B C y
  have hN {V : Set M} (hV : IsOpen V)
      (A B : (y : M) → Qa (𝓡 n) y)
      (hA : S V A) (hB : S V B) : S V (N A B) :=
    D.baN hV A B hA hB
  have hBr {V : Set M} (hV : IsOpen V)
      (A B : (y : M) → Qa (𝓡 n) y)
      (hA : S V A) (hB : S V B) : S V (Br A B) := by
    intro y hy
    exact ((hA.contMDiffAt (hV.mem_nhds hy)).mlieBracket_vectorField
      (hB.contMDiffAt (hV.mem_nhds hy))
      (m := ⊤) (n := ⊤) (by simp)).contMDiffWithinAt
  have hRf {V : Set M} (hV : IsOpen V)
      (A B C : (y : M) → Qa (𝓡 n) y)
      (hA : S V A) (hB : S V B) (hC : S V C) : S V (Rf A B C) :=
    ((hN hV A _ hA (hN hV B C hB hC)).sub_section
      (hN hV B _ hB (hN hV A C hA hC))).sub_section
        (hN hV _ C (hBr hV A B hA hB) hC)
  have m5 {V : Set M} (hV : IsOpen V)
      (B C : (y : M) → Qa (𝓡 n) y)
      (hB : S V B) (hC : S V C) :
      Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞
        (fun z => D.e4 z (B z) (C z)) V := by
    intro y hy
    let e := trivializationAt (Qb ℝ (Fin n)) (Qa (𝓡 n)) y
    have he : y ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' y
    let b0 := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let W := V ∩ e.baseSet
    have hW : IsOpen W := hV.inter e.open_baseSet
    have hyW : y ∈ W := ⟨hy, he⟩
    let E := e.localFrame b0
    let q := fun (i : Fin n) (z : M) =>
      e.localFrameCoeff (𝓡 n) b0 i z (Rf (E i) B C z)
    have hBW : S W B := hB.mono inter_subset_left
    have hCW : S W C := hC.mono inter_subset_left
    have hE (i : Fin n) : S W (E i) :=
      (e.contMDiffOn_localFrame_baseSet (I := 𝓡 n) ∞ b0 i).mono
        (inter_subset_right : W ⊆ e.baseSet)
    have hq (i : Fin n) : Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞ (q i) W :=
      contMDiffOn_localFrameCoeff b0 hW
        (inter_subset_right : W ⊆ e.baseSet)
        (hRf hW (E i) B C (hE i) hBW hCW) i
    have hsum : Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞
        (fun z => ∑ i, q i z) W :=
      contMDiffOn_finsetSum (fun i _hi => hq i)
    have htrace {z : M} (hz : z ∈ W) :
        D.e4 z (B z) (C z) = ∑ i, q i z := by
      rw [cR3 D z (B z) (C z)
        (e.basisAt b0 hz.2)]
      apply Finset.sum_congr rfl
      intro i _hi
      change _ = e.localFrameCoeff (𝓡 n) b0 i z (Rf (E i) B C z)
      rw [e.localFrameCoeff_apply_of_mem_baseSet b0 hz.2 (Rf (E i) B C) i]
      apply congrArg (fun v => (e.basisAt b0 hz.2).repr v i)
      have hEi : E i z = e.basisAt b0 hz.2 i :=
        e.localFrame_apply_of_mem_baseSet b0 hz.2
      rw [← hEi]
      exact bSd D hW (E i) B C
        (hE i) hBW hCW hz
    have hEq : (fun z => D.e4 z (B z) (C z)) =ᶠ[𝓝 y]
        (fun z => ∑ i, q i z) :=
      Filter.eventuallyEq_of_mem (hW.mem_nhds hyW) (fun z hz => htrace hz)
    exact ((hsum.contMDiffAt (hW.mem_nhds hyW)).congr_of_eventuallyEq
      hEq).contMDiffWithinAt
  have vPv {V : Set M} (hV : IsOpen V) (f : M → ℝ)
      (hf : Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞ f V)
      (A : (y : M) → Qa (𝓡 n) y) (hA : S V A) :
      Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞
        (fun y => mvfderiv (𝓡 n) f y (A y)) V := by
    have hf' : Qd (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
        (Function.uncurry (fun (_s : ℝ) (y : M) => f y)) (univ ×ˢ V) :=
      hf.comp (I := 𝓘(ℝ, ℝ).prod (𝓡 n)) contMDiffOn_snd
        (fun _ hp => hp.2)
    have hs := eRh
      (f := fun (_s : ℝ) (y : M) => f y) (J := univ) hV hf' A hA
    have hi : Qd (𝓡 n) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
        (fun y : M => ((0 : ℝ), y)) V :=
      contMDiffOn_const.prodMk contMDiffOn_id
    simpa only [Function.comp_def] using
      hs.comp hi (fun _ hy => ⟨mem_univ (0 : ℝ), hy⟩)
  have vPw {V : Set M} (hV : IsOpen V)
      (A B C : (y : M) → Qa (𝓡 n) y)
      (hA : S V A) (hB : S V B) (hC : S V C) :
      Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞ (a4r A B C) V := by
    have hd := vPv hV
      (fun y => D.e4 y (B y) (C y)) (m5 hV B C hB hC) A hA
    have hAB := hN hV A B hA hB
    have hAC := hN hV A C hA hC
    simpa only [a4r, N, Pi.sub_apply] using
      (hd.sub (m5 hV (N A B) C hAB hC)).sub
        (m5 hV B (N A C) hB hAC)
  let bPF := fun (A B C E : (y : M) → Qa (𝓡 n) y) (y : M) =>
    mvfderiv (𝓡 n) (a4r B C E) y (A y) -
      a4r (N A B) C E y - a4r B (N A C) E y - a4r B C (N A E) y
  let B0 := fun (A B : (y : M) → Qa (𝓡 n) y) (y : M) =>
    deriv (fun s => (F.connection s).connection B y (A y)) t
  let P0 := fun (A B C : (y : M) → Qa (𝓡 n) y) (y : M) =>
    g.inner y (B0 A B y) (C y)
  let d9u := fun (A B C : (y : M) → Qa (𝓡 n) y) (y : M) =>
    N A (B0 B C) y - B0 (N A B) C y - B0 B (N A C) y
  let d9v := fun s => (F.connection s).curvature x (X x) (Y x) (Z x)
  change Qj d9v (deriv d9v t) t ∧
    g.inner x (deriv d9v t) (W x) =
      -bPF X Y Z W x - bPF X Z Y W x + bPF X W Y Z x +
        bPF Y X Z W x + bPF Y Z X W x - bPF Y W X Z x
  have hmd (A : (y : M) → Qa (𝓡 n) y) (hA : S U A)
      {y : M} (hy : y ∈ U) :
      Qk (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) (T% A) y :=
    (hA.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
  have lyX (A B C : (y : M) → Qa (𝓡 n) y)
      (hA : S U A) (hB : S U B) (hC : S U C) :
      Qk (𝓡 n) 𝓘(ℝ, ℝ) (a4r A B C) x :=
    ((vPw hU A B C hA hB hC).contMDiffAt
      (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hB0 (A B : (y : M) → Qa (𝓡 n) y)
      (hA : S U A) (hB : S U B) : S U (B0 A B) := by
    simpa only [B0] using
      (c1C (F.metric 0) hU
        (fun s y => (F.connection s).connection B y (A y))
        (contMDiffOn_connection_family_apply F.smooth F.connection hU B A hB hA) ht).2
  have lC (f : M → ℝ) (hf : Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞ f U)
      {y : M} (hy : y ∈ U) (a : Qa (𝓡 n) y) :
      fderiv ℝ (fun z => f ((extChartAt (𝓡 n) y).symm z))
          ((extChartAt (𝓡 n) y) y) a = mvfderiv (𝓡 n) f y a := by
    let ch := extChartAt (𝓡 n) y
    have hcy : ch y ∈ ch.target := mem_extChartAt_target y
    have dbg : ch.symm (ch y) = y := ch.left_inv (mem_extChartAt_source y)
    have cmI := hf.contMDiffAt (hU.mem_nhds hy)
    have hch : Qn 𝓘(ℝ, Qb ℝ (Fin n)) (𝓡 n) ∞
        ch.symm (ch y) :=
      (contMDiffOn_extChartAt_symm (I := 𝓡 n) y).contMDiffAt
        (extChartAt_target_mem_nhds' hcy)
    have b5z : mfderiv 𝓘(ℝ, Qb ℝ (Fin n)) (𝓡 n)
        ch.symm (ch y) = ContinuousLinearMap.id ℝ
          (Qa (𝓡 n) (ch y)) := by
      simpa only [(𝓡 n).range_eq_univ, mfderivWithin_univ] using
        (mfderivWithin_range_extChartAt_symm (I := 𝓡 n) (x := y))
    have hdf : fderiv ℝ (fun z => f (ch.symm z)) (ch y) =
        mvfderiv (𝓡 n) f y := by
      rw [← mfderiv_eq_fderiv]
      change mvfderiv 𝓘(ℝ, Qb ℝ (Fin n))
        (f ∘ ch.symm) (ch y) = _
      have hf' : Qk (𝓡 n) 𝓘(ℝ, ℝ) f (ch.symm (ch y)) := by
        simpa only [dbg] using cmI.mdifferentiableAt (by simp)
      rw [mvfderiv_comp (ch y) hf' (hch.mdifferentiableAt (by simp)), b5z]
      change mvfderiv (𝓡 n) f (ch.symm (ch y)) = mvfderiv (𝓡 n) f y
      rw [dbg]
    exact congrArg (fun L => L a) hdf
  have gxg (A B C : (y : M) → Qa (𝓡 n) y)
      (hA : S U A) (hB : S U B) (hC : S U C)
      {y : M} (hy : y ∈ U) :
      P0 A B C y = -a4r A B C y - a4r B C A y + a4r C A B y := by
    let ch := extChartAt (𝓡 n) y
    let cr := fun (P Q R : (z : M) → Qa (𝓡 n) z) =>
      fderiv ℝ (fun z => D.e4 (ch.symm z) (Q (ch.symm z)) (R (ch.symm z)))
          (ch y) (P y) -
        D.e4 y (N P Q y) (R y) - D.e4 y (Q y) (N P R y)
    have hh := (fiQ F ht hU A B C hA hB hC hy).2
    change P0 A B C y = -cr A B C - cr B C A + cr C A B at hh
    have hcr (P Q R : (z : M) → Qa (𝓡 n) z)
        (hQ : S U Q) (hR : S U R) : cr P Q R = a4r P Q R y := by
      dsimp only [cr, a4r, N]
      rw [lC (fun z => D.e4 z (Q z) (R z)) (m5 hU Q R hQ hR) hy (P y)]
    rw [hcr A B C hB hC, hcr B C A hC hA, hcr C A B hA hB] at hh
    exact hh
  have ikx (y : M) (a b : Qa (𝓡 n) y) :
      D.e4 y a b = D.e4 y b a := by
    have he (a b : Qa (𝓡 n) y) :
        Qj (fun s => (F.metric s).inner y a b) (-2 * D.e4 y a b) t :=
      (F.equation t (interior_subset ht) y a b).hasDerivAt
        (mem_interior_iff_mem_nhds.mp ht)
    have hb := (he b a).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (fun s => (F.metric s).symm y a b))
    have hh := (he a b).unique hb
    linarith only [hh]
  have jG6 (A B C : (y : M) → Qa (𝓡 n) y) :
      a4r A B C = a4r A C B := by
    have hf : (fun y => D.e4 y (B y) (C y)) =
        (fun y => D.e4 y (C y) (B y)) :=
      funext fun y => ikx y (B y) (C y)
    funext y
    dsimp only [a4r]
    rw [hf, ikx y (D.connection B y (A y)) (C y),
      ikx y (B y) (D.connection C y (A y))]
    ring
  have vPx (A B C E : (y : M) → Qa (𝓡 n) y) (y : M) :
      bPF A B C E y = bPF A B E C y := by
    dsimp only [bPF]
    rw [jG6 B C E, jG6 (N A B) C E,
      jG6 B (N A C) E, jG6 B C (N A E)]
    ring
  have cQ9 (A B C E : (y : M) → Qa (𝓡 n) y)
      (hB : S U B) (hC : S U C) (hE : S U E) :
      mvfderiv (𝓡 n) (P0 B C E) x (A x) =
        -mvfderiv (𝓡 n) (a4r B C E) x (A x) -
          mvfderiv (𝓡 n) (a4r C E B) x (A x) +
          mvfderiv (𝓡 n) (a4r E B C) x (A x) := by
    have heq : P0 B C E =ᶠ[𝓝 x]
        (fun y => -a4r B C E y - a4r C E B y + a4r E B C y) :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hx)
        (fun y hy => gxg B C E hB hC hE hy)
    have h₁ := lyX B C E hB hC hE
    have h₂ := lyX C E B hC hE hB
    have h₃ := lyX E B C hE hB hC
    calc
      _ = mvfderiv (𝓡 n)
          (fun y => -a4r B C E y - a4r C E B y + a4r E B C y) x (A x) := by
        dsimp only [mvfderiv]
        rw [heq.mfderiv_eq (I := 𝓡 n) (I' := 𝓘(ℝ, ℝ)), heq.eq_of_nhds]
      _ = _ := by
        rw [mvfderiv_fun_add (g := fun y => -a4r B C E y - a4r C E B y)
          (g' := a4r E B C) (h₁.neg.sub h₂) h₃, add_apply,
          mvfderiv_fun_sub (g := fun y => -a4r B C E y) (g' := a4r C E B)
            h₁.neg h₂, sub_apply, mvfderiv_fun_neg, neg_apply]
  have ckz (A B C E : (y : M) → Qa (𝓡 n) y)
      (hB : S U B) (hC : S U C) (hE : S U E) :
      g.inner x (d9u A B C x) (E x) =
        mvfderiv (𝓡 n) (P0 B C E) x (A x) -
          P0 (N A B) C E x - P0 B (N A C) E x - P0 B C (N A E) x := by
    dsimp only [d9u, P0]
    rw [D.cbs A (B0 B C) E
      (hmd _ (hB0 B C hB hC) hx) (hmd E hE hx)]
    simp only [map_sub, sub_apply]
    dsimp only [N]
    ring
  have cqT (A B C E : (y : M) → Qa (𝓡 n) y)
      (hA : S U A) (hB : S U B) (hC : S U C) (hE : S U E) :
      g.inner x (d9u A B C x) (E x) =
        -bPF A B C E x - bPF A C B E x + bPF A E B C x := by
    have hh : g.inner x (d9u A B C x) (E x) =
        -bPF A B C E x - bPF A C E B x + bPF A E B C x := by
      rw [ckz A B C E hB hC hE, cQ9 A B C E hB hC hE,
        gxg (N A B) C E (hN hU A B hA hB) hC hE hx,
        gxg B (N A C) E hB (hN hU A C hA hC) hE hx,
        gxg B C (N A E) hB hC (hN hU A E hA hE) hx]
      dsimp only [bPF]
      ring
    rw [vPx A C E B x] at hh
    exact hh
  have hd := vPy F ht hU X Y Z hX hY hZ hx
  change Qj d9v (d9u X Y Z x - d9u Y X Z x) t at hd
  refine ⟨hd.differentiableAt.hasDerivAt, ?_⟩
  rw [hd.deriv, map_sub, sub_apply,
    cqT X Y Z W hX hY hZ hW, cqT Y X Z W hY hX hZ hW]
  ring
theorem o3W
    {J : Set ℝ} (F : bY n M J) {t : ℝ} (ht : t ∈ interior J)
    {U : Set M} (hU : IsOpen U)
    (X Y Z : (x : M) → Qa (𝓡 n) x)
    (hX : Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞ (T% X) U)
    (hY : Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞ (T% Y) U)
    (hZ : Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞ (T% Z) U)
    {x : M} (hx : x ∈ U) :
    letI : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
      ⟨(F.metric 0).toRiemannianMetric⟩
    let D := F.connection t
    let b := (F.metric t).orthonormalBasis x
    let E := fun i => FiberBundle.extend (Qb ℝ (Fin n)) (b i)
    let N := fun (A B : (y : M) → Qa (𝓡 n) y) y =>
      D.connection B y (A y)
    let R := fun (A B C : (y : M) → Qa (𝓡 n) y) y =>
      D.abO A B C y
    let K := fun (A B C W : (y : M) → Qa (𝓡 n) y) y =>
      N A (R B C W) y - R (N A B) C W y -
        R B (N A C) W y - R B C (N A W) y
    (F.metric t).inner x
      (deriv (fun s => (F.connection s).connection Y x (X x)) t) (Z x) =
      -(∑ i, (F.metric t).inner x (K X (E i) Y Z x) (b i)) -
        (∑ i, (F.metric t).inner x (K Y (E i) Z X x) (b i)) +
        ∑ i, (F.metric t).inner x (K Z (E i) X Y x) (b i) := by
  classical
  let : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
    ⟨(F.metric 0).toRiemannianMetric⟩
  let D := F.connection t
  let g := F.metric t
  let ι := Fin (Module.finrank ℝ (Qa (𝓡 n) x))
  let b := g.orthonormalBasis x
  let b0 : Module.Basis ι ℝ (Qa (𝓡 n) x) :=
    letI : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    b.toBasis
  let E := fun i : ι => FiberBundle.extend (Qb ℝ (Fin n)) (b i)
  let N := fun (A B : (y : M) → Qa (𝓡 n) y) y =>
    D.connection B y (A y)
  let R := fun (A B C : (y : M) → Qa (𝓡 n) y) y =>
    D.abO A B C y
  let K := fun (A B C W : (y : M) → Qa (𝓡 n) y) y =>
    N A (R B C W) y - R (N A B) C W y -
      R B (N A C) W y - R B C (N A W) y
  let a4r := fun (A B C : (y : M) → Qa (𝓡 n) y) =>
    mvfderiv (𝓡 n) (fun y => D.e4 y (B y) (C y)) x (A x) -
      D.e4 x (N A B x) (C x) - D.e4 x (B x) (N A C x)
  let ch := extChartAt (𝓡 n) x
  let cr := fun (A B C : (y : M) → Qa (𝓡 n) y) =>
    fderiv ℝ (fun z => D.e4 (ch.symm z) (B (ch.symm z)) (C (ch.symm z)))
        (ch x) (A x) - D.e4 x (N A B x) (C x) -
      D.e4 x (B x) (N A C x)
  have lC (f : M → ℝ) (hf : Qk (𝓡 n) 𝓘(ℝ, ℝ) f x)
      (a : Qa (𝓡 n) x) :
      fderiv ℝ (fun z => f (ch.symm z)) (ch x) a = mvfderiv (𝓡 n) f x a := by
    have hcx : ch x ∈ ch.target := mem_extChartAt_target x
    have dbg : ch.symm (ch x) = x := ch.left_inv (mem_extChartAt_source x)
    have hch : Qn 𝓘(ℝ, Qb ℝ (Fin n)) (𝓡 n) ∞
        ch.symm (ch x) :=
      (contMDiffOn_extChartAt_symm (I := 𝓡 n) x).contMDiffAt
        (extChartAt_target_mem_nhds' hcx)
    have b5z : mfderiv 𝓘(ℝ, Qb ℝ (Fin n)) (𝓡 n)
        ch.symm (ch x) = ContinuousLinearMap.id ℝ
          (Qa (𝓡 n) (ch x)) := by
      simpa only [(𝓡 n).range_eq_univ, mfderivWithin_univ] using
        (mfderivWithin_range_extChartAt_symm (I := 𝓡 n) (x := x))
    have hdf : fderiv ℝ (fun z => f (ch.symm z)) (ch x) = mvfderiv (𝓡 n) f x := by
      rw [← mfderiv_eq_fderiv]
      change mvfderiv 𝓘(ℝ, Qb ℝ (Fin n)) (f ∘ ch.symm) (ch x) = _
      have hf' : Qk (𝓡 n) 𝓘(ℝ, ℝ) f (ch.symm (ch x)) := by
        simpa only [dbg] using hf
      rw [mvfderiv_comp (ch x) hf' (hch.mdifferentiableAt (by simp)), b5z]
      change mvfderiv (𝓡 n) f (ch.symm (ch x)) = mvfderiv (𝓡 n) f x
      rw [dbg]
    exact congrArg (fun L => L a) hdf
  have hcr (A B C : (y : M) → Qa (𝓡 n) y)
      (hB : Qd (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞ (T% B) U)
      (hC : Qd (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞ (T% C) U) :
      cr A B C = a4r A B C := by
    have hf : Qk (𝓡 n) 𝓘(ℝ, ℝ)
        (fun y => D.e4 y (B y) (C y)) x :=
      (vPz F ht hU B C hB hC hx).mdifferentiableAt (by simp)
    dsimp only [cr, a4r]
    rw [lC (fun y => D.e4 y (B y) (C y)) hf (A x)]
  have hb0 (i : ι) : b0 i = b i := by
    simp only [b0, OrthonormalBasis.coe_toBasis]
  have azW (v : Qa (𝓡 n) x) (i : ι) :
      b0.repr v i = g.inner x v (b i) := by
    let : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    change (g.orthonormalBasis x).toBasis.repr v i =
      g.inner x v ((g.orthonormalBasis x) i)
    rw [OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
    exact g.symm x _ _
  have htrace (A B C : (y : M) → Qa (𝓡 n) y)
      (hA : Qd (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞ (T% A) U)
      (hB : Qd (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞ (T% B) U)
      (hC : Qd (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞ (T% C) U) :
      a4r A B C = ∑ i, g.inner x (K A (E i) B C x) (b i) := by
    have hh := o3X D hU A B C hA hB hC hx b0
    change a4r A B C = ∑ i, b0.repr
      (K A (FiberBundle.extend (Qb ℝ (Fin n)) (b0 i)) B C x) i at hh
    simpa only [azW, hb0, E] using hh
  have hh := (fiQ F ht hU X Y Z hX hY hZ hx).2
  change g.inner x (deriv (fun s => (F.connection s).connection Y x (X x)) t) (Z x) =
    -cr X Y Z - cr Y Z X + cr Z X Y at hh
  rw [hcr X Y Z hY hZ, hcr Y Z X hZ hX, hcr Z X Y hX hY,
    htrace X Y Z hX hY hZ, htrace Y Z X hY hZ hX, htrace Z X Y hZ hX hY] at hh
  exact hh
set_option synthInstance.maxHeartbeats 800000 in
theorem vO4
    {J : Set ℝ} (F : bY n M J) {t : ℝ} (ht : t ∈ interior J) (x : M) :
    letI : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
      ⟨(F.metric 0).toRiemannianMetric⟩
    ∃ B : Qa (𝓡 n) x →ₗ[ℝ]
        Qa (𝓡 n) x →ₗ[ℝ] Qa (𝓡 n) x,
      ∀ {U : Set M}, IsOpen U →
      ∀ (X Y : (y : M) → Qa (𝓡 n) y),
        Qd (𝓡 n)
          ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞ (T% X) U →
        Qd (𝓡 n)
          ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞ (T% Y) U →
        x ∈ U → B (X x) (Y x) =
          deriv (fun s => (F.connection s).connection Y x (X x)) t := by
  classical
  let : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
    ⟨(F.metric 0).toRiemannianMetric⟩
  let c1D := fun (X Y : (y : M) → Qa (𝓡 n) y) =>
    deriv (fun s => (F.connection s).connection Y x (X x)) t
  let g := F.metric t
  let D := F.connection t
  let V := Qb ℝ (Fin n)
  let : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let ι := Fin (Module.finrank ℝ (Qa (𝓡 n) x))
  let b := g.orthonormalBasis x
  obtain ⟨T, hT⟩ := fQ7 D x
  let sigma := fun (u v w : Qa (𝓡 n) x) =>
    -(∑ i : ι, g.inner x (T u (b i) v w) (b i)) -
      (∑ i : ι, g.inner x (T v (b i) w u) (b i)) +
      ∑ i : ι, g.inner x (T w (b i) u v) (b i)
  let B0 := fun (u v : Qa (𝓡 n) x) =>
    ∑ o : ι, sigma u v (b o) • b o
  have vPA (u u' v w : Qa (𝓡 n) x) :
      sigma (u + u') v w = sigma u v w + sigma u' v w := by
    simp only [sigma, map_add, LinearMap.add_apply, add_apply,
      Finset.sum_add_distrib]
    ring
  have vPB (c : ℝ) (u v w : Qa (𝓡 n) x) :
      sigma (c • u) v w = c * sigma u v w := by
    simp only [sigma, map_smul, LinearMap.smul_apply, smul_apply,
      smul_eq_mul, ← Finset.mul_sum]
    ring
  have vPC (u v v' w : Qa (𝓡 n) x) :
      sigma u (v + v') w = sigma u v w + sigma u v' w := by
    simp only [sigma, map_add, LinearMap.add_apply, add_apply,
      Finset.sum_add_distrib]
    ring
  have vPD (c : ℝ) (u v w : Qa (𝓡 n) x) :
      sigma u (c • v) w = c * sigma u v w := by
    simp only [sigma, map_smul, LinearMap.smul_apply, smul_apply,
      smul_eq_mul, ← Finset.mul_sum]
    ring
  let B := LinearMap.mk₂ ℝ B0
    (by
      intro u u' v
      simp only [B0, vPA, add_smul, Finset.sum_add_distrib])
    (by
      intro c u v
      simp only [B0, vPB, mul_smul, Finset.smul_sum])
    (by
      intro u v v'
      simp only [B0, vPC, add_smul, Finset.sum_add_distrib])
    (by
      intro c u v
      simp only [B0, vPD, mul_smul, Finset.smul_sum])
  refine ⟨B, ?_⟩
  intro U hU X Y hX hY hx
  change B0 (X x) (Y x) = c1D X Y
  let e := trivializationAt V (Qa (𝓡 n)) x
  let E := fun i : ι => FiberBundle.extend V (b i)
  let W := U ∩ e.baseSet
  have hW : IsOpen W := hU.inter e.open_baseSet
  have hxW : x ∈ W := ⟨hx, FiberBundle.mem_baseSet_trivializationAt' x⟩
  let S := fun P : (y : M) → Qa (𝓡 n) y =>
    Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% P) W
  have hXs : S X := hX.mono inter_subset_left
  have hYs : S Y := hY.mono inter_subset_left
  have hE (i : ι) : S (E i) := by
    have hc : Qd (𝓡 n) 𝓘(ℝ, V) ∞
        (fun _y : M => (e ⟨x, b i⟩).2) e.baseSet := contMDiffOn_const
    have hec : Qd (𝓡 n) 𝓘(ℝ, V) ∞
        (fun y => (e ⟨y, E i y⟩).2) e.baseSet := by
      apply hc.congr
      intro y hy
      change (e ⟨y, e.symm y (e ⟨x, b i⟩).2⟩).2 = (e ⟨x, b i⟩).2
      simpa only using congrArg Prod.snd (e.apply_mk_symm hy (e ⟨x, b i⟩).2)
    have hext : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞
        (T% (E i)) e.baseSet := by
      intro y hy
      rw [e.contMDiffWithinAt_section _ hy]
      exact hec y hy
    exact hext.mono inter_subset_right
  have hEx (i : ι) : E i x = b i := FiberBundle.extend_apply_self V (b i)
  let N := fun (P Q : (y : M) → Qa (𝓡 n) y) y =>
    D.connection Q y (P y)
  let R := fun (A B C : (y : M) → Qa (𝓡 n) y) y =>
    D.abO A B C y
  let K := fun (P A B C : (y : M) → Qa (𝓡 n) y) y =>
    N P (R A B C) y - R (N P A) B C y -
      R A (N P B) C y - R A B (N P C) y
  have hK (P A B C : (y : M) → Qa (𝓡 n) y)
      (hP : S P) (hA : S A) (hB : S B) (hC : S C) :
      K P A B C x = T (P x) (A x) (B x) (C x) :=
    (hT hW P A B C hP hA hB hC hxW).symm
  have hpair (o : ι) :
      g.inner x (c1D X Y) (b o) = sigma (X x) (Y x) (b o) := by
    have hh := o3W
      F ht hW X Y (E o) hXs hYs (hE o) hxW
    change g.inner x (c1D X Y) (E o x) =
      -(∑ i : ι, g.inner x (K X (E i) Y (E o) x) (b i)) -
        (∑ i : ι, g.inner x (K Y (E i) (E o) X x) (b i)) +
        ∑ i : ι, g.inner x (K (E o) (E i) X Y x) (b i) at hh
    simp_rw [hK X (E _) Y (E o) hXs (hE _) hYs (hE o),
      hK Y (E _) (E o) X hYs (hE _) (hE o) hXs,
      hK (E o) (E _) X Y (hE o) (hE _) hXs hYs, hEx] at hh
    exact hh
  have azW (o : ι) :
      b.repr (c1D X Y) o = sigma (X x) (Y x) (b o) := by
    rw [OrthonormalBasis.repr_apply_apply]
    change g.inner x (b o) (c1D X Y) = sigma (X x) (Y x) (b o)
    rw [g.symm, hpair]
  calc
    B0 (X x) (Y x) = ∑ o : ι, b.repr (c1D X Y) o • b o := by
      simp only [B0, azW]
    _ = c1D X Y := b.sum_repr (c1D X Y)
end PoincareMT.bY.Local
end
section
open Set Bundle
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.bY.Frame
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qb ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {a b : ℝ}
theorem yVg
    (hC : kD.{u}) (F : bY n M (Ico a b))
    {t : ℝ} (ht : t ∈ Ioo a b) (x : M)
    (u v w z : Qa (𝓡 n) x) :
    Qj
      (fun s => (F.connection s).jW x
        (anK F s x u) (anK F s x v)
        (anK F s x w) (anK F s x z))
      ((F.connection t).agS (F.connection t).wX x
          ![anK F t x u, anK F t x v,
            anK F t x w, anK F t x z] +
        2 * ((F.connection t).aua x
            (anK F t x u) (anK F t x v)
            (anK F t x w) (anK F t x z) -
          (F.connection t).aua x
            (anK F t x u) (anK F t x v)
            (anK F t x z) (anK F t x w) -
          (F.connection t).aua x
            (anK F t x u) (anK F t x z)
            (anK F t x v) (anK F t x w) +
          (F.connection t).aua x
            (anK F t x u) (anK F t x w)
            (anK F t x v) (anK F t x z))) t := by
  let : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
    ⟨(F.metric a).toRiemannianMetric⟩
  have anc (q : Qa (𝓡 n) x) :
      Qr (fun s => anK F s x q)
        (bEC (F.connection t) x (anK F t x q)) (Ico a b) t := by
    have h := (lGu F ⟨ht.1.le, ht.2⟩ x).clm_apply
      (hasDerivWithinAt_const t (Ico a b) q)
    simpa only [map_zero, add_zero, ContinuousLinearMap.comp_apply,
      pgI F x ⟨ht.1.le, ht.2⟩, bEC] using h
  have hinterior : t ∈ interior (Ico a b) := by simpa only [interior_Ico] using ht
  exact (wkR hC F hinterior x
    (fun s => anK F s x u) (fun s => anK F s x v)
    (fun s => anK F s x w) (fun s => anK F s x z)
    (anc u) (anc v) (anc w) (anc z)).hasDerivAt
      (mem_interior_iff_mem_nhds.mp hinterior)
theorem mhz
    (F : bY n M (Ico a b)) {t : ℝ} (ht : t ∈ Ico a b) :
    Jb (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n) →L[ℝ] Qb ℝ (Fin n))) ∞
      (fun x => TotalSpace.mk'
        (Qb ℝ (Fin n) →L[ℝ] Qb ℝ (Fin n))
        (E := fun y => Qa (𝓡 n) y →L[ℝ] Qa (𝓡 n) y)
        x (anK F t x)) := by
  rw [← contMDiffOn_univ]
  exact (lGt F).comp
    (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ _ => ⟨ht, mem_univ _⟩)
end PoincareMT.bY.Frame
end
section
open scoped Manifold ContDiff Bundle
open Set
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qb ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
theorem ffX (D : aO g) :
    D.j7 (b5P g) = 0 := by
  classical
  let : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  funext y v
  let E := Qb ℝ (Fin n)
  let e := trivializationAt E (Qa (𝓡 n) : M → Type _) y
  have hy : y ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' y
  let X : Fin 4 → (z : M) → Qa (𝓡 n) z :=
    fun i ↦ FiberBundle.extend E (v i.succ)
  have hX (i : Fin 4) : Qn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞ (T% (X i)) y :=
    (avC (v i.succ)).contMDiffAt (e.open_baseSet.mem_nhds hy)
  let k (i j : Fin 4) : M → ℝ := fun z ↦ g.inner z (X i z) (X j z)
  have hk (i j : Fin 4) : Qk (𝓡 n) 𝓘(ℝ, ℝ) (k i j) y :=
    ((hX i).inner_bundle (hX j)).mdifferentiableAt (by simp)
  have aCY (i j : Fin 4) : k i j y = g.inner y (v i.succ) (v j.succ) := by
    simp only [k, X, FiberBundle.extend_apply_self]
  have d7 (i j : Fin 4) : mvfderiv (𝓡 n) (k i j) y (v 0) =
      g.inner y (D.connection (X i) y (v 0)) (v j.succ) +
        g.inner y (v i.succ) (D.connection (X j) y (v 0)) := by
    simpa only [X, FiberBundle.extend_apply_self] using!
      bFF D (FiberBundle.extend E (v 0))
        ((hX i).mdifferentiableAt (by simp)) ((hX j).mdifferentiableAt (by simp))
  change mvfderiv (𝓡 n) (fun z ↦ k 0 2 z * k 1 3 z - k 0 3 z * k 1 2 z) y (v 0) -
    ∑ i : Fin 4, b5P g y
      (Function.update (fun j ↦ v j.succ) i (D.connection (X i) y (v 0))) = 0
  have hsub := mvfderiv_fun_sub ((hk 0 2).mul (hk 1 3)) ((hk 0 3).mul (hk 1 2))
  simp only [Pi.mul_def] at hsub
  rw [hsub, mvfderiv_fun_mul (hk 0 2) (hk 1 3), mvfderiv_fun_mul (hk 0 3) (hk 1 2)]
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, d7, aCY]
  simp [b5P, Fin.sum_univ_succ, Function.update]
  ring
set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency false in
theorem uZs
    (D : aO g) (m : ℝ)
    (hmin : ∀ (y : M) (a b : Qa (𝓡 n) y),
      m * aj1 g y a b ≤ D.jW y a b a b)
    (x : M) (u v : Qa (𝓡 n) x)
    (aag : D.jW x u v u v = m * aj1 g x u v) :
    0 ≤ D.agS D.wX x ![u, v, u, v] := by
  classical
  let G := b5P g
  have hG : vX G := eso g
  have hR : vX D.wX :=
    isSmoothCovariantTensor_riemannEvaluation D
  let S : r6 n M 4 := fun y w ↦ D.wX y w - m * G y w
  have hS : vX S := by
    constructor
    · intro y
      obtain ⟨A, hA⟩ := hR.1 y
      obtain ⟨B, hB⟩ := hG.1 y
      refine ⟨A - m • B, ?_⟩
      intro w
      simp only [S, hA, hB, sub_apply, smul_apply, smul_eq_mul]
    · intro U hU X hX
      exact (hR.2 U hU X hX).sub (contMDiffOn_const.mul (hG.2 U hU X hX))
  have w8 (y : M) (w : Fin 5 → Qa (𝓡 n) y) :
      D.j7 S y w =
        D.j7 D.wX y w -
          m * D.j7 G y w := by
    let E := Qb ℝ (Fin n)
    let e := trivializationAt E (Qa (𝓡 n) : M → Type _) y
    have hy : y ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' y
    let X : Fin 4 → (z : M) → Qa (𝓡 n) z :=
      fun i ↦ FiberBundle.extend E (w i.succ)
    have hX (i : Fin 4) : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞
        (T% (X i)) e.baseSet := avC (w i.succ)
    let f : M → ℝ := fun z ↦ D.wX z (fun i ↦ X i z)
    let k : M → ℝ := fun z ↦ G z (fun i ↦ X i z)
    have hf : Qk (𝓡 n) 𝓘(ℝ, ℝ) f y :=
      ((hR.2 e.baseSet e.open_baseSet X hX).contMDiffAt
        (e.open_baseSet.mem_nhds hy)).mdifferentiableAt (by simp)
    have hk : Qk (𝓡 n) 𝓘(ℝ, ℝ) k y :=
      ((hG.2 e.baseSet e.open_baseSet X hX).contMDiffAt
        (e.open_baseSet.mem_nhds hy)).mdifferentiableAt (by simp)
    have hmk : mvfderiv (𝓡 n) (fun z ↦ m * k z) y = m • mvfderiv (𝓡 n) k y := by
      rw [mvfderiv_fun_mul mdifferentiableAt_const hk]
      simp only [mvfderiv_const, smul_zero, add_zero]
    have hsub : mvfderiv (𝓡 n) (fun z ↦ f z - m * k z) y =
        mvfderiv (𝓡 n) f y - m • mvfderiv (𝓡 n) k y := by
      have h := mvfderiv_fun_sub hf ((mdifferentiableAt_const (c := m)).mul hk)
      simpa only [Pi.mul_def, hmk] using! h
    let C (i : Fin 4) := Function.update (fun j ↦ w j.succ) i (D.connection (X i) y (w 0))
    change mvfderiv (𝓡 n) (fun z ↦ f z - m * k z) y (w 0) -
        (∑ i, (D.wX y (C i) - m * G y (C i))) =
      (mvfderiv (𝓡 n) f y (w 0) - ∑ i, D.wX y (C i)) -
        m * (mvfderiv (𝓡 n) k y (w 0) - ∑ i, G y (C i))
    rw [hsub]
    simp only [sub_apply, smul_apply, smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  have fO : D.j7 S =
      D.j7 D.wX := by
    funext y w
    have hz : D.j7 G y w = 0 :=
      congrFun (congrFun (ffX D) y) w
    simpa only [hz, mul_zero, sub_zero] using w8 y w
  have kJ : D.aaC S 2 =
      D.aaC D.wX 2 := by
    simp only [aO.aaC, fO]
  have bgJ : D.agS S = D.agS D.wX := by
    funext y w
    simp only [aO.agS, kJ]
  have hpair (a b c d : Qa (𝓡 n) x) :
      S x ![a, b, c, d] = S x ![c, d, a, b] := by
    change D.jW x a b c d - m *
        (g.inner x a c * g.inner x b d - g.inner x a d * g.inner x b c) =
      D.jW x c d a b - m *
        (g.inner x c a * g.inner x d b - g.inner x c b * g.inner x d a)
    rw [cf3 D x a b c d,
      g.symm x c a, g.symm x d b, g.symm x c b, g.symm x d a]
    ring
  have hdiag (y : M) (a b : Qa (𝓡 n) y) :
      S y ![a, b, a, b] = D.jW y a b a b - m * aj1 g y a b := by
    change D.jW y a b a b - m *
        (g.inner y a a * g.inner y b b - g.inner y a b * g.inner y b a) = _
    rw [g.symm y b a]
    simp only [aj1, pow_two]
  rw [← bgJ]
  apply ica D hS isOpen_univ (mem_univ x) hpair
    (fun y _ a b ↦ by rw [hdiag]; exact sub_nonneg.mpr (hmin y a b)) u v
  rw [hdiag]
  exact sub_eq_zero.mpr aag
end PoincareMT.aaH
end
section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter Topology
open scoped Manifold ContDiff Bundle intervalIntegral
universe uM
namespace PoincareMT.acL
variable {n : ℕ} {M : Type uM} [MetricSpace M]
  [Qe (Qb ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
noncomputable local instance : Qi (Qb ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance : Qo ℝ (Qb ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
noncomputable local instance :
    Qi (Qb ℝ (Fin n) →L[ℝ] Qb ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance :
    Qo ℝ (Qb ℝ (Fin n) →L[ℝ] Qb ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
def deB {J : Set ℝ} (F : bY n M J) (T : ℝ)
    (x : M) (a b : ℝ) (γ : ℝ → M) (w : axc (Qb ℝ (Fin n)) a b) : Prop :=
  ∀ (ξ : ℝ → M), Qg ξ (Icc a b) → ξ a = γ a → ξ b = γ b →
    MapsTo ξ (Icc a b) (chartAt (Qb ℝ (Fin n)) x).source →
    ∀ v : axc (Qb ℝ (Fin n)) a b,
      (∀ s ∈ Icc a b, extChartAt (𝓡 n) x (ξ s) = extChartAt (𝓡 n) x (ξ a) +
        ∫ r in a..s, v r) →
      a9q F T x a b γ w ≤ a9q F T x a b ξ v
set_option maxHeartbeats 800000 in
theorem iEN {J : Set ℝ} (F : bY n M J)
    (jo : kD.{uM}) (T : ℝ) {a b : ℝ} (hab : a < b)
    (x : M) (γ : ℝ → M) (hγ : Qg γ (Icc a b))
    (hsrc : MapsTo γ (Icc a b) (chartAt (Qb ℝ (Fin n)) x).source)
    (htime : ∀ s ∈ Icc a b, T - s ^ 2 ∈ interior J)
    (w : axc (Qb ℝ (Fin n)) a b)
    (hw : ∀ s ∈ Icc a b, extChartAt (𝓡 n) x (γ s) =
      extChartAt (𝓡 n) x (γ a) + ∫ r in a..s, w r)
    (hmin : deB F T x a b γ w)
    (η ν : ℝ → Qb ℝ (Fin n))
    (hη : Qg η (Icc a b)) (hν : Qg ν (Icc a b))
    (hd : ∀ s ∈ Ioo a b, Qj η (ν s) s)
    (hηa : η a = 0) (hηb : η b = 0) :
    (∫ s in a..b,
      aAB (ac9 F T x) (s, extChartAt (𝓡 n) x (γ s))
          (η s) (w s) (w s) / 2 +
        ac9 F T x (s, extChartAt (𝓡 n) x (γ s)) (w s) (ν s) +
        aAB (ay9 F T x) (s, extChartAt (𝓡 n) x (γ s)) (η s)) = 0 := by
  let e := extChartAt (𝓡 n) x
  let u : ℝ → Qb ℝ (Fin n) := e ∘ γ
  have aG9 : MapsTo γ (Icc a b) e.source := by
    simpa only [e, extChartAt_source] using hsrc
  have hu : Qg u (Icc a b) :=
    (continuousOn_extChartAt (I := 𝓡 n) x).comp hγ aG9
  obtain ⟨K, hK, hKt, huK, δ, hδ, hδ1, hδK⟩ :=
    iBj x γ hγ hsrc η hη
  obtain ⟨C, hC, hcoeff⟩ := mjm F jo T x K hK hKt htime
  obtain ⟨D₁, hD₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hη
  obtain ⟨D₂, hD₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hν
  let D := |D₁| + |D₂|
  have hD : 0 ≤ D := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hdir : ∀ s ∈ Icc a b, ‖η s‖ ≤ D ∧ ‖ν s‖ ≤ D := by
    intro s hs
    have h₁ := hD₁ s hs
    have h₂ := hD₂ s hs
    dsimp only [D]
    constructor <;> linarith [le_abs_self D₁, le_abs_self D₂, abs_nonneg D₁, abs_nonneg D₂]
  have hsub : Icc a b ×ˢ K ⊆ aVU F T x :=
    fun z hz ↦ ⟨htime z.1 hz.1, hKt hz.2⟩
  have hG := bhO F T x
  have hV := cKA F jo T x
  have hDG := cT5 (aTO F T x) _ hG
  have hDV := cT5 (aTO F T x) _ hV
  let f : ℝ → ℝ := fun ε ↦ ∫ s in a..b,
    ac9 F T x (s, u s + ε • η s) (w s + ε • ν s) (w s + ε • ν s) / 2 +
      ay9 F T x (s, u s + ε • η s)
  have hf := (iBl hab.le hδ hδ1 hC hD K u w η ν hu
    (Lp.memLp w) hη hν
    (fun s v ↦ ac9 F T x (s, v))
    (fun s v ↦ ay9 F T x (s, v))
    (fun s v ↦ aAB (ac9 F T x) (s, v))
    (fun s v ↦ aAB (ay9 F T x) (s, v))
    (hG.continuousOn.mono hsub) (hV.continuousOn.mono hsub)
    (hDG.mono hsub) (hDV.mono hsub)
    (fun ε hε s hs ↦ hδK ε (abs_lt.mpr hε) hs)
    (fun s hs v hv ↦ bPA (aTO F T x) _ hG
      (hsub ⟨hs, hv⟩))
    (fun s hs v hv ↦ bPA (aTO F T x) _ hV
      (hsub ⟨hs, hv⟩))
    (fun s hs v hv ↦ eXr F T x (hsub ⟨hs, hv⟩))
    hcoeff hdir).2
  have mjn : MemLp ν 2 (volume.restrict (Icc a b)) :=
    (bJE hν).mono_exponent le_top
  have hbase : a9q F T x a b γ w = f 0 := by
    have h := iER F jo T hab.le x γ hγ hsrc
      (fun s hs ↦ interior_subset (htime s hs)) u
      (fun s hs ↦ (e.left_inv (aG9 hs)).symm) w w Filter.EventuallyEq.rfl
    simpa only [f, zero_smul, add_zero] using h
  have hlocal : IsLocalMin f 0 := by
    have hnhds : Ioo (-δ) δ ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ
    filter_upwards [hnhds] with ε hε
    have htarget : MapsTo (fun s ↦ e (γ s) + ε • η s) (Icc a b) e.target :=
      fun s hs ↦ hKt (hδK ε (abs_lt.mpr hε) hs)
    obtain ⟨ξ, v, hξ, hξa, hξb, bQm, mjo, hv, _, mjp⟩ :=
      iBk hab.le x γ hγ hsrc w hw η ν hη hd mjn hηa hηb ε htarget
    have afT := iER F jo T hab.le x ξ hξ bQm
      (fun s hs ↦ interior_subset (htime s hs)) (fun s ↦ u s + ε • η s)
      (fun s _ ↦ mjo s) v (fun s ↦ w s + ε • ν s) hv
    change a9q F T x a b ξ v = f ε at afT
    rw [← hbase, ← afT]
    exact hmin ξ hξ hξa hξb bQm v mjp
  exact hlocal.hasDerivAt_eq_zero hf
set_option maxHeartbeats 800000 in
theorem j2b {J : Set ℝ} (F : bY n M J)
    (jo : kD.{uM}) (T : ℝ) {a b : ℝ} (hab : a < b)
    (x : M) (γ : ℝ → M) (hγ : Qg γ (Icc a b))
    (hsrc : MapsTo γ (Icc a b) (chartAt (Qb ℝ (Fin n)) x).source)
    (htime : ∀ s ∈ Icc a b, T - s ^ 2 ∈ interior J)
    (w : axc (Qb ℝ (Fin n)) a b)
    (hw : ∀ s ∈ Icc a b, extChartAt (𝓡 n) x (γ s) =
      extChartAt (𝓡 n) x (γ a) + ∫ r in a..s, w r)
    (hmin : deB F T x a b γ w) :
    Qh ℝ 1 ((extChartAt (𝓡 n) x) ∘ γ) (Icc a b) := by
  let e := extChartAt (𝓡 n) x
  let u : ℝ → Qb ℝ (Fin n) := e ∘ γ
  have aG9 : MapsTo γ (Icc a b) e.source := by
    simpa only [e, extChartAt_source] using hsrc
  have hu : Qg u (Icc a b) :=
    (continuousOn_extChartAt (I := 𝓡 n) x).comp hγ aG9
  have hpair : Qg (fun s ↦ (s, u s)) (Icc a b) := continuousOn_id.prodMk hu
  have hdom : MapsTo (fun s ↦ (s, u s)) (Icc a b) (aVU F T x) :=
    fun s hs ↦ ⟨htime s hs, e.map_source (aG9 hs)⟩
  let G := fun s ↦ ac9 F T x (s, u s)
  let DG := fun s ↦ aAB (ac9 F T x) (s, u s)
  let DV := fun s ↦ aAB (ay9 F T x) (s, u s)
  have hG : Qg G (Icc a b) :=
    (bhO F T x).continuousOn.comp hpair hdom
  have hDG : Qg DG (Icc a b) :=
    (cT5 (aTO F T x) _
      (bhO F T x)).comp hpair hdom
  have hDV : Qg DV (Icc a b) :=
    (cT5 (aTO F T x) _
      (cKA F jo T x)).comp hpair hdom
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hG
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hDG
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hDV
  let C := |C₀| + |C₁| + |C₂|
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hbound : ∀ s ∈ Icc a b, ‖G s‖ ≤ C ∧ ‖DG s‖ ≤ C ∧ ‖DV s‖ ≤ C := by
    intro s hs
    have h₀ := hC₀ s hs
    have h₁ := hC₁ s hs
    have h₂ := hC₂ s hs
    dsimp only [C]
    refine ⟨?_, ?_, ?_⟩ <;>
      linarith [le_abs_self C₀, le_abs_self C₁, le_abs_self C₂,
        abs_nonneg C₀, abs_nonneg C₁, abs_nonneg C₂]
  let A := fun s ↦ aGl F T x (s, u s)
  let B := fun s ↦ Ring.inverse (A s)
  let Q := fun s ↦ aQC (DG s) (DV s) (w s)
  have hA : Qg A (Icc a b) :=
    (iEP F T x).continuousOn.comp hpair hdom
  have hB : Qg B (Icc a b) :=
    (iEM F T x).continuousOn.comp hpair hdom
  have hinv : ∀ s ∈ Icc a b, ∀ v : Qb ℝ (Fin n), B s (A s v) = v :=
    fun s hs v ↦ cyC _ (f1F F T x (hdom hs)) v
  have boN (s : ℝ) : A s (w s) = aPc (G s) (w s) := rfl
  obtain ⟨hP, hQ⟩ := eQV hab.le hC w (Lp.memLp w)
    G DG DV hG hDG hDV hbound
  have aaj : ∀ φ : ℝ → ℝ, Qx ℝ ∞ φ → Qs φ →
      tsupport φ ⊆ Ioo a b → (∫ s in a..b, deriv φ s • A s (w s)) =
        -(∫ s in a..b, φ s • Q s) := by
    intro φ hφ _ fiO
    have hφa : φ a = 0 := image_eq_zero_of_notMem_tsupport
      (fun ha ↦ (lt_irrefl a) (fiO ha).1)
    have hφb : φ b = 0 := image_eq_zero_of_notMem_tsupport
      (fun hb ↦ (lt_irrefl b) (fiO hb).2)
    have aX7 (z : Qb ℝ (Fin n)) :
        (∫ s in a..b, DG s (φ s • z) (w s) (w s) / 2 +
          G s (w s) (deriv φ s • z) + DV s (φ s • z)) = 0 := by
      apply iEN F jo T hab x γ hγ hsrc htime w hw hmin
        (fun s ↦ φ s • z) (fun s ↦ deriv φ s • z)
        (hφ.continuous.continuousOn.smul continuousOn_const)
        ((hφ.continuous_deriv (by simp)).continuousOn.smul continuousOn_const)
      · intro s _
        exact ((hφ.differentiable (by simp)) s).hasDerivAt.smul_const z
      · simp only [hφa, zero_smul]
      · simp only [hφb, zero_smul]
    exact (iBm hab.le hC w (Lp.memLp w)
      G DG DV hG hDG hDV hbound φ hφ aX7).2.2
  obtain ⟨c, q, _, _, _, _, _, _, hreg⟩ := iBn hab u w hw A B hA hB hinv
    Q hQ hP aaj
  exact hreg
end PoincareMT.acL
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qb ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
noncomputable def oX (x : M) (v : Qb ℝ (Fin n))
    (y : M) : Qa (𝓡 n) y :=
  (trivializationAt (Qb ℝ (Fin n)) (Qa (𝓡 n)) x).symmL ℝ y v
theorem aXO (x : M) (v : Qb ℝ (Fin n)) :
    Qd (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞
      (fun y ↦ Bundle.TotalSpace.mk' (Qb ℝ (Fin n)) y (oX x v y))
      (chartAt (Qb ℝ (Fin n)) x).source := by
  let e := trivializationAt (Qb ℝ (Fin n)) (Qa (𝓡 n)) x
  have hmap : Qd (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞
      (fun y : M ↦ (y, v)) e.baseSet := contMDiffOn_id.prodMk contMDiffOn_const
  apply (e.contMDiffOn_symm.comp hmap (fun y hy ↦ e.mem_target.mpr hy)).congr
  intro y hy
  rw [show oX x v y = e.symm y v from Bundle.Trivialization.symmL_apply e hy v]
  exact e.mk_symm hy v
theorem ii8 {x y : M}
    (hy : y ∈ (chartAt (Qb ℝ (Fin n)) x).source)
    (v : Qb ℝ (Fin n)) :
    oX x v y = VectorField.mpullback (𝓡 n) (𝓡 n)
      (extChartAt (𝓡 n) x) (fun _ ↦ v) y := by
  symm
  have hy' : y ∈ (extChartAt (𝓡 n) x).source := by simpa only [extChartAt_source] using hy
  apply (isInvertible_mfderiv_extChartAt (I := 𝓡 n) hy').inverse_apply_eq.mpr
  rw [← TangentBundle.continuousLinearMapAt_trivializationAt hy]
  exact (Bundle.Trivialization.continuousLinearMapAt_symmL (R := ℝ)
    (trivializationAt (Qb ℝ (Fin n)) (Qa (𝓡 n)) x) hy v).symm
theorem dbP {x y : M}
    (hy : y ∈ (chartAt (Qb ℝ (Fin n)) x).source)
    (v w : Qb ℝ (Fin n)) :
    VectorField.mlieBracket (𝓡 n) (oX x v) (oX x w) y = 0 := by
  have htwo : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    change (↑(2 : ℕ∞) : ℕ∞ω) ≤ ↑(⊤ : ℕ∞)
    exact WithTop.coe_le_coe.mpr le_top
  letI : Qf (𝓡 n) (minSmoothness ℝ 2) M := IsManifold.of_le htwo
  have heq (z : Qb ℝ (Fin n)) : oX x z =ᶠ[𝓝 y]
      VectorField.mpullback (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) x) (fun _ ↦ z) := by
    filter_upwards [(chartAt (Qb ℝ (Fin n)) x).open_source.mem_nhds hy] with p hp
    exact ii8 hp z
  rw [(heq v).mlieBracket_vectorField_eq (heq w)]
  have hconst (z : Qb ℝ (Fin n)) :=
    ((contMDiffAt_vectorSpace_iff_contDiffAt
      (𝕜 := ℝ) (V := fun _ ↦ z) (x := extChartAt (𝓡 n) x y) (n := (1 : ℕ∞ω))).mpr
      contDiffAt_const).mdifferentiableAt one_ne_zero
  have lC : Qn (𝓡 n) (𝓡 n) ∞ (extChartAt (𝓡 n) x) y :=
    contMDiffAt_extChartAt' (I := 𝓡 n) (n := ∞) hy
  rw [← VectorField.mpullback_mlieBracket (hconst v) (hconst w)
    lC htwo]
  have hzero : VectorField.mlieBracket (𝓡 n)
      (fun _ : Qb ℝ (Fin n) ↦ v) (fun _ : Qb ℝ (Fin n) ↦ w) = 0 := by
    funext q
    change VectorField.mlieBracketWithin (𝓡 n) (fun _ ↦ v) (fun _ ↦ w) univ q = 0
    rw [VectorField.mlieBracketWithin_eq_lieBracketWithin]
    simp [VectorField.lieBracketWithin]
  rw [hzero, VectorField.mpullback_zero]
  rfl
theorem qbs (g : RiemannianMetric n M) (D : aO g)
    {x y : M} (hy : y ∈ (chartAt (Qb ℝ (Fin n)) x).source)
    (v w : Qb ℝ (Fin n)) :
    g.inner y (D.connection (oX x v) y (oX x v y)) (oX x w y) =
      mvfderiv (𝓡 n) (fun p ↦ g.inner p (oX x v p) (oX x w p)) y
        (oX x v y) -
      (1 / 2 : ℝ) * mvfderiv (𝓡 n)
        (fun p ↦ g.inner p (oX x v p) (oX x v p)) y (oX x w y) := by
  letI : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hdiff (z : Qb ℝ (Fin n)) :
      Qk (𝓡 n) ((𝓡 n).prod (𝓡 n))
        (fun p ↦ Bundle.TotalSpace.mk' (Qb ℝ (Fin n)) p (oX x z p)) y :=
    ((aXO x z y hy).contMDiffAt
      ((chartAt (Qb ℝ (Fin n)) x).open_source.mem_nhds hy)).mdifferentiableAt
      (by simp)
  have mD : D.connection (oX x w) y (oX x v y) =
      D.connection (oX x v) y (oX x w y) := by
    have h := D.connection.torsion_eq_zero_iff.mp D.aTg (hdiff v) (hdiff w)
    rw [dbP hy v w] at h
    exact sub_eq_zero.mp h
  have h₁ := D.a7t.mvfderiv_inner_eq (oX x v) (hdiff v) (hdiff w)
  have h₂ := D.a7t.mvfderiv_inner_eq (oX x w) (hdiff v) (hdiff v)
  change mvfderiv (𝓡 n) (fun p ↦ g.inner p (oX x v p) (oX x w p)) y
      (oX x v y) =
      g.inner y (D.connection (oX x v) y (oX x v y)) (oX x w y) +
      g.inner y (oX x v y) (D.connection (oX x w) y (oX x v y)) at h₁
  change mvfderiv (𝓡 n) (fun p ↦ g.inner p (oX x v p) (oX x v p)) y
      (oX x w y) =
      g.inner y (D.connection (oX x v) y (oX x w y)) (oX x v y) +
      g.inner y (oX x v y) (D.connection (oX x v) y (oX x w y)) at h₂
  rw [mD] at h₁
  rw [g.symm y (D.connection (oX x v) y (oX x w y)) (oX x v y)] at h₂
  linarith
theorem f1x {x y : M}
    (hy : y ∈ (chartAt (Qb ℝ (Fin n)) x).source)
    (v : Qb ℝ (Fin n)) :
    oX x v y = mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) x).symm
      (extChartAt (𝓡 n) x y) v := by
  unfold oX
  rw [TangentBundle.symmL_trivializationAt hy]
  simp only [modelWithCornersSelf_coe, range_id, mfderivWithin_univ]
  rfl
theorem dGg {x y : M}
    (hy : y ∈ (chartAt (Qb ℝ (Fin n)) x).source)
    (f : M → ℝ) (hf : Qk (𝓡 n) (𝓘(ℝ, ℝ)) f y)
    (v : Qb ℝ (Fin n)) :
    fderiv ℝ (f ∘ (extChartAt (𝓡 n) x).symm) (extChartAt (𝓡 n) x y) v =
      mvfderiv (𝓡 n) f y (oX x v y) := by
  let e := extChartAt (𝓡 n) x
  have hy' : y ∈ e.source := by simpa only [e, extChartAt_source] using hy
  have htarget : e y ∈ e.target := e.map_source hy'
  have hinv : Qn (𝓡 n) (𝓡 n) ∞ e.symm (e y) :=
    (contMDiffOn_extChartAt_symm (I := 𝓡 n) x _ htarget).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 n) x).mem_nhds htarget)
  have h := mvfderiv_comp_apply_of_eq (e y) hf (hinv.mdifferentiableAt (by simp))
    (e.left_inv hy') v
  change mfderiv (𝓡 n) (𝓘(ℝ, ℝ)) (f ∘ e.symm) (e y) v =
    mvfderiv (𝓡 n) f y (mfderiv (𝓡 n) (𝓡 n) e.symm (e y) v) at h
  rw [mfderiv_eq_fderiv, ← f1x hy v] at h
  exact h
theorem gMc {J : Set ℝ} (F : bY n M J)
    (T : ℝ) {x y : M} (hy : y ∈ (chartAt (Qb ℝ (Fin n)) x).source)
    {s : ℝ} (ht : T - s ^ 2 ∈ interior J) (v w : Qb ℝ (Fin n)) :
    Qj (fun r ↦ ac9 F T x (r, extChartAt (𝓡 n) x y) v w)
      (4 * s * (F.connection (T - s ^ 2)).e4 y (oX x v y) (oX x w y)) s := by
  have hy' : y ∈ (extChartAt (𝓡 n) x).source := by simpa only [extChartAt_source] using hy
  have heq : (fun r ↦ ac9 F T x (r, extChartAt (𝓡 n) x y) v w) =
      (fun r ↦ (F.metric (T - r ^ 2)).inner y (oX x v y) (oX x w y)) := by
    funext r
    unfold ac9
    rw [(extChartAt (𝓡 n) x).left_inv hy', cCW _ hy]
    rfl
  rw [heq]
  have aoC := (F.equation (T - s ^ 2) (interior_subset ht) y
    (oX x v y) (oX x w y)).hasDerivAt (mem_interior_iff_mem_nhds.mp ht)
  have htime : Qj (fun r : ℝ ↦ T - r ^ 2) (-(2 * s)) s := by
    simpa using (hasDerivAt_pow 2 s).const_sub T
  convert aoC.comp s htime using 1 <;> first | rfl | ring
end PoincareMT.acL
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT.abG
section Bilinear
variable {E : Type*} [Qi E] [Qo ℝ E]
  {ι : Type*}
theorem qdT [Fintype ι] (b : Module.Basis ι ℝ E)
    (B : E →L[ℝ] E →L[ℝ] ℝ) (u v : E) :
    B u v = ∑ i, ∑ j, (b.repr u i * b.repr v j) * B (b i) (b j) := by
  calc
    B u v = B (∑ i, b.repr u i • b i) (∑ j, b.repr v j • b j) := by
      rw [b.sum_repr, b.sum_repr]
    _ = _ := by
      simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
theorem y2Q [Finite ι] {α : Type*} {l : Filter α}
    (b : Module.Basis ι ℝ E) {B : α → E →L[ℝ] E →L[ℝ] ℝ} {B₀ : E →L[ℝ] E →L[ℝ] ℝ}
    (h : ∀ i j, Tendsto (fun a ↦ B a (b i) (b j)) l (𝓝 (B₀ (b i) (b j)))) (u v : E) :
    Tendsto (fun a ↦ B a u v) l (𝓝 (B₀ u v)) := by
  let := Fintype.ofFinite ι
  have hf : (fun a ↦ B a u v) =
      (fun a ↦ ∑ i, ∑ j, (b.repr u i * b.repr v j) * B a (b i) (b j)) := by
    funext a
    exact qdT b (B a) u v
  rw [hf, qdT b B₀ u v]
  exact tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦
    (h i j).const_mul (b.repr u i * b.repr v j)
end Bilinear
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qb ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
theorem y2R (G : alj F T iE p)
    (hmax : 0 < iE) (hT : T ∈ J) (ko : Icc (T - iE) T ⊆ J)
    (x u v : Qb ℝ (Fin n)) :
    Tendsto (fun s : ℝ ↦ (s⁻¹) ^ 2 *
      axQ (F.metric (T - s ^ 2)) (aym G (s ^ 2)) x u v)
      (𝓝[>] (0 : ℝ)) (𝓝 (4 * inner ℝ u v)) := by
  let B := fun s : ℝ ↦ (s⁻¹) ^ 2 •
    axQ (F.metric (T - s ^ 2)) (aym G (s ^ 2)) x
  let B₀ : Qb ℝ (Fin n) →L[ℝ] Qb ℝ (Fin n) →L[ℝ] ℝ :=
    (4 : ℝ) • innerSL ℝ
  have h := qdU G hmax hT ko x
  have dbG (i j : Fin n) :
      Tendsto (fun s ↦ B s (EuclideanSpace.basisFun (Fin n) ℝ i)
        (EuclideanSpace.basisFun (Fin n) ℝ j)) (𝓝[>] (0 : ℝ))
        (𝓝 (B₀ (EuclideanSpace.basisFun (Fin n) ℝ i)
          (EuclideanSpace.basisFun (Fin n) ℝ j))) := by
    change Tendsto (fun s ↦ (s⁻¹) ^ 2 *
      axQ (F.metric (T - s ^ 2)) (aym G (s ^ 2)) x
        (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ j)) _
      (𝓝 (4 * inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ i)
        (EuclideanSpace.basisFun (Fin n) ℝ j)))
    rw [OrthonormalBasis.inner_eq_ite]
    exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h i) j
  exact y2Q (EuclideanSpace.basisFun (Fin n) ℝ).toBasis dbG u v
end PoincareMT.abG
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qb ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M] [T3Space M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
set_option backward.isDefEq.respectTransparency false in
theorem qdW
    (G : alj F T iE p) (hmax : 0 < iE)
    (hT : T ∈ J) (ko : Icc (T - iE) T ⊆ J)
    (acn : azg F (Icc (T - iE) T))
    (x : Qb ℝ (Fin n)) :
    Tendsto (fun τ : ℝ ↦ bQo G τ x) (𝓝[>] (0 : ℝ))
      (𝓝 ((2 : ℝ) ^ n * Real.exp (-‖x‖ ^ 2))) := by
  have hA := qdS G hmax hT ko acn
    (apY (F.metric T) p x)
  rw [f0S, real_inner_self_eq_norm_sq] at hA
  have hJ := y2T G hmax hT ko x
  have hprod := hJ.mul (Real.continuous_exp.continuousAt.tendsto.comp hA.neg)
  have aek : Tendsto (fun s : ℝ ↦ bQo G (s ^ 2) x)
      (𝓝[>] (0 : ℝ)) (𝓝 ((2 : ℝ) ^ n * Real.exp (-‖x‖ ^ 2))) := by
    apply hprod.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hpow : Real.rpow (s ^ 2) (-(n : ℝ) / 2) = (s ^ n)⁻¹ := by
      rw [Real.rpow_eq_pow, ← Real.rpow_natCast_mul hs.le 2]
      norm_num only [Nat.cast_ofNat]
      rw [show (2 : ℝ) * (-(n : ℝ) / 2) = -(n : ℝ) by ring,
        Real.rpow_neg hs.le, Real.rpow_natCast]
    simp only [bQo, hpow, Real.sqrt_sq hs.le, Function.comp_def]
    ring
  have yT : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact Real.sqrt_pos.2 hs
  apply (aek.comp yT).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp only [Function.comp_def, Real.sq_sqrt hs.le]
end PoincareMT.abG
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
structure gwU : Prop where
  comparison : ∃ l8 : ℝ, 0 < l8 ∧
    ∀ {g₀ : k5},
      ∀ D : ayb.{u} g₀,
        anJ * D.flow.parameters.epsilon ≤ l8 →
        Nonempty (aO9 D)
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology BigOperators intervalIntegral
universe u
namespace PoincareMT
structure ff2 : Prop where
  induction : ∀ S : afB.{u},
      Nonempty (aKm.{u} S)
end PoincareMT
end
