/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import PoincareCore.Part099
import PoincareCore.Part100
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open CategoryTheory Limits TopologicalSpace Set
universe u
namespace Poincare.Topology
variable {I Y W : Type u} [TopologicalSpace I] [TopologicalSpace Y] [TopologicalSpace W]
theorem aeSp [T2Space W]
    (f : C(I, W)) (hf : _root_.Topology.IsOpenEmbedding f)
    (R : Compacts W) (hR : (R : Set W) ⊆ Set.range f)
    (S : Compacts I) (hRS : (R : Set W) ⊆ f '' (S : Set I)) (q : Nat) :
    cNQ f hf R hR q =
      arR hRS q ≫
        (a45 f hf S q).hom ≫
          aJr S q := by
  let T := b4d f hf R hR
  have hRT : (R : Set W) ⊆ f '' (T : Set I) :=
    (e8b f hf R hR).symm.le
  have hTS : T ≤ S := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := hRS hx
    exact hf.injective hxy ▸ hy
  change arR hRT q ≫
      (a45 f hf T q).hom ≫
        aJr T q = _
  rw [← emg hTS q,
    ← jcW_assoc f hf hTS q,
    ← Category.assoc,
    c6T hRT (image_mono hTS) q]
theorem aeR3 [T2Space W]
    (f : C(I, W)) (hf : _root_.Topology.IsOpenEmbedding f)
    (S : Compacts I) (hS : (S.map f f.continuous : Set W) ⊆ Set.range f) (q : Nat) :
    cNQ f hf (S.map f f.continuous) hS q =
      (a45 f hf S q).hom ≫
        aJr S q := by
  have hS' : (S.map f f.continuous : Set W) ⊆ f '' (S : Set I) := Subset.refl _
  rw [aeSp f hf
    (S.map f f.continuous) hS S hS' q]
  have hid : arR hS' q =
      𝟙 (aRE (f '' (S : Set I)) q) :=
    jcY (f '' (S : Set I)) q
  exact (congrArg (fun k => k ≫
    (a45 f hf S q).hom ≫
      aJr S q) hid).trans (Category.id_comp _)
theorem nJI
    [T2Space Y] [T2Space W]
    (f : C(I, Y)) (g : C(Y, W)) (t : C(I, W))
    (hf : _root_.Topology.IsOpenEmbedding f) (hg : _root_.Topology.IsOpenEmbedding g)
    (ht : _root_.Topology.IsOpenEmbedding t) (heq : t = g.comp f)
    (R : Compacts W) (hR : (R : Set W) ⊆ Set.range t)
    (A : Compacts Y) (hRA : (R : Set W) ⊆ g '' (A : Set Y)) (q : Nat) :
    cNQ t ht R hR q ≫
        aMP f hf q =
      arR hRA q ≫
        (a45 g hg A q).hom ≫
          aJr A q := by
  let S := b4d t ht R hR
  have hRS : (R : Set W) ⊆ t '' (S : Set I) :=
    (e8b t ht R hR).symm.le
  have hSR : S.map t t.continuous = R := by
    apply Compacts.ext
    exact e8b t ht R hR
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  exact aeSh
    f g t hf hg ht heq S R A hSR hRS hRA q c
end Poincare.Topology
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open CategoryTheory HomologicalComplex Set TopologicalSpace
universe u
namespace Poincare.Topology
theorem gkg
    {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [T2Space X] [T2Space Y] [T2Space Z] [LocallyCompactSpace X]
    [LocallyCompactSpace Y]
    (f : C(X, Y)) (g : C(Y, Z))
    (hf : _root_.Topology.IsOpenEmbedding f)
    (hg : _root_.Topology.IsOpenEmbedding g)
    (cNS : ∀ z : Z, aiG ({z} : Set Z) 3)
    (x : X) :
    bNV (g.comp f) (hg.comp hf) cNS x =
      bNV f hf
        (bNV g hg cNS) x := by
  let hK : f '' ({x} : Set X) ⊆ ({f x} : Set Y) := by
    rintro y ⟨z, hz, rfl⟩
    rw [mem_singleton_iff] at hz
    subst z
    rfl
  let hG : g '' (f '' ({x} : Set X)) ⊆ ({g (f x)} : Set Z) := by
    intro z hz
    rcases hz with ⟨y, ⟨w, hw, rfl⟩, rfl⟩
    rw [mem_singleton_iff] at hw
    subst w
    rfl
  let h1 : g '' ({f x} : Set Y) ⊆ ({g (f x)} : Set Z) := by
    rintro z ⟨w, hw, rfl⟩
    rw [mem_singleton_iff] at hw
    subst w
    rfl
  let h2 : g '' (f '' ({x} : Set X)) ⊆ g '' ({f x} : Set Y) :=
    image_mono hK
  let hc : g '' (f '' ({x} : Set X)) ⊆ (g.comp f) '' ({x} : Set X) := by
    rintro z ⟨y, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨w, hw, rfl⟩
  let hC1 : (g.comp f) '' ({x} : Set X) ⊆ ({g (f x)} : Set Z) := by
    rintro z ⟨w, hw, rfl⟩
    rw [mem_singleton_iff] at hw
    subst w
    rfl
  let mf := homologyMap (aFZ f hf.injective ({x} : Set X)) 3
  let mg := homologyMap (aFZ g hg.injective
    (f '' ({x} : Set X))) 3
  let : IsIso mf := e6N f hf
    ⟨{x}, isCompact_singleton⟩ 3
  let : IsIso mg := e6N g hg
    ⟨f '' ({x} : Set X), isCompact_singleton.image f.continuous⟩ 3
  have hnat := jcV g hg.injective hK
  have eml := congrArg (fun k => homologyMap k 3) hnat
  rw [homologyMap_comp, homologyMap_comp] at eml
  have aeU1 := dKY g hg cNS (f x)
  have smT := congrArg (fun k => k
      (bNV g hg cNS (f x))) eml
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, aeU1] at smT
  have kE8 := smT.symm
  change mg (ahH hK 3
      (bNV g hg cNS (f x))) =
    ahH h2 3
      (ahH h1 3 (cNS (g (f x)))) at kE8
  have h2O := bVv h2 h1 3
    (cNS (g (f x)))
  rw [h2O] at kE8
  have aeU2 : ahH (h2.trans h1) 3
      (cNS (g (f x))) = ahH hG 3
      (cNS (g (f x))) := by
    congr 1
  rw [aeU2] at kE8
  have hcomp := congrArg (fun k => homologyMap k 3)
    (nJC f g hf.injective hg.injective
      ({x} : Set X) hc)
  rw [homologyMap_comp, homologyMap_comp] at hcomp
  have hleft := congrArg (fun k => k
      (bNV (g.comp f) (hg.comp hf) cNS x)) hcomp
  simp only [ModuleCat.comp_apply] at hleft
  have lai := dKY (g.comp f) (hg.comp hf) cNS x
  rw [lai] at hleft
  have bxs :
      mg (mf (bNV (g.comp f) (hg.comp hf) cNS x)) =
      ahH hG 3 (cNS (g (f x))) := by
    have hrc1 := bVv hc hC1 3
      (cNS (g (f x)))
    have hrcG : ahH (hc.trans hC1) 3
        (cNS (g (f x))) = ahH hG 3
        (cNS (g (f x))) := by
      congr 1
    exact hleft.trans (by
      change ahH hc 3
          (ahH hC1 3 (cNS (g (f x)))) = _
      rw [hrc1, hrcG])
  have aeU5 := dKY f hf
    (bNV g hg cNS) x
  have bN6 := congrArg (fun a => mg a) aeU5
  rw [kE8] at bN6
  apply (ModuleCat.mono_iff_injective mf).mp inferInstance
  apply (ModuleCat.mono_iff_injective mg).mp inferInstance
  exact bxs.trans bN6.symm
theorem slR
    {Y : Type u} [TopologicalSpace Y] [T2Space Y] [RegularSpace Y]
    [LocallyCompactSpace Y]
    (U V : Set Y) (hU : IsOpen U) (hV : IsOpen V)
    [LocallyCompactSpace ↥(U ∩ V)] [LocallyCompactSpace ↥(U ∪ V)]
    (hDY : ∀ L : Set Y, IsCompact L → aTK L 3)
    (ade : ∀ y : Y, aiG ({y} : Set Y) 3)
    (alY : ∀ y : Y, ∃ B : Set Y, IsOpen B ∧ y ∈ B ∧
      ∃ c : aiG B 3, ∀ z : Y, ∀ hz : z ∈ B,
        ahH (singleton_subset_iff.mpr hz) 3 c = ade z)
    (K : Compacts ↥(U ∩ V)) :
    homologyMap (aFZ
      (bKF U V hU)
      (cXP U V hU hV).injective
      (K : Set ↥(U ∩ V))) 3
        (aBO
          (an8 (U ∩ V) hDY (hU.inter hV))
          (akm (hU.inter hV) ade)
          K (an9 (hU.inter hV) ade alY)) =
      aBO
        (an8 (U ∪ V) hDY (hU.union hV))
        (akm (hU.union hV) ade)
        (K.map (bKF U V hU)
          (bKF U V hU).continuous)
        (an9 (hU.union hV) ade alY) := by
  refine gkf
    (an8 (U ∩ V) hDY (hU.inter hV))
    (an8 (U ∪ V) hDY (hU.union hV))
    (akm (hU.inter hV) ade)
    (akm (hU.union hV) ade)
    (an9 (hU.inter hV) ade alY)
    (an9 (hU.union hV) ade alY)
    (bKF U V hU)
    (cXP U V hU hV) ?_ K
  intro x
  have hval :
      (bsi (U ∪ V)).comp
          (bKF U V hU) =
        bsi (U ∩ V) := by
    ext y
    rfl
  have hc := gkg
    (bKF U V hU)
    (bsi (U ∪ V))
    (cXP U V hU hV)
    (d2g (U ∪ V) (hU.union hV)) ade x
  have hp := dKY
    (bKF U V hU)
    (cXP U V hU hV)
    (akm (hU.union hV) ade) x
  have hc' :
      akm (hU.inter hV) ade x =
        bNV
          (bKF U V hU)
          (cXP U V hU hV)
          (akm (hU.union hV) ade) x := by
    change bNV (bsi (U ∩ V)) _ ade x = _
    convert hc using 1
    · cases hval
      rfl
    · simp [akm]
  rw [hc']
  simpa [akm, bsi,
    bKF] using hp
end Poincare.Topology
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal ContDiff
namespace Poincare.Analysis.Elliptic
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
theorem yAY
    {O U : Set E} (hO : IsOpen O) (hU : IsOpen U)
    (hUc : IsCompact (closure U)) (elU : closure U ⊆ O)
    [IsFiniteMeasure (volume.restrict O)] [IsFiniteMeasure (volume.restrict U)]
    {u : ℕ → E → ℝ} {v : E → ℝ}
    {F : ℕ → Fin d → E → ℝ} {f : ℕ → E → ℝ}
    {A : ℕ → E → Fin d → Fin d → ℝ} {B : E → Fin d → Fin d → ℝ}
    {L : ℝ≥0} {c C D : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hlim : TendstoUniformlyOn u v atTop O) (a0q : TendstoUniformlyOn A B atTop O)
    (z4 : ∀ᶠ k in atTop,
      LipschitzOnWith L (u k) O ∧
      (∀ i, MemLp (F k i) 2 (volume.restrict O)) ∧
      MemLp (f k) 2 (volume.restrict O) ∧
      (∀ x ∈ O, |f k x| ≤ C) ∧ (∀ i x, x ∈ O → |F k i x| ≤ C) ∧
      (∀ x ∈ O, ∀ w : Fin d → ℝ,
        c * ∑ i, (w i) ^ 2 ≤ ∑ i, ∑ j, A k x i j * w j * w i) ∧
      (∀ x ∈ O, ∀ i, F k i x =
        -(∑ j, A k x i j * fderiv ℝ (u k) x (EuclideanSpace.single j 1))) ∧
      (∀ (ψ : E → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ O → (∀ x, 0 ≤ ψ x) →
        (∫ x in O, ∑ i, F k i x * fderiv ℝ ψ x (EuclideanSpace.single i 1)) ≤
          ∫ x in O, f k x * ψ x))
    {φ : E → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ)
    (hφO : tsupport φ ⊆ O) (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1)
    (hφU : ∀ x ∈ U, φ x = 1)
    (hdφ : ∀ i x, x ∈ O → |fderiv ℝ φ x (EuclideanSpace.single i 1)| ≤ D)
    (i : Fin d) :
    Tendsto (fun k => ∫ x in U,
      (fderiv ℝ (u k) x (EuclideanSpace.single i 1) -
        fderiv ℝ v x (EuclideanSpace.single i 1)) ^ 2) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp z4
  have htail (k : ℕ) := hN (k + N) (Nat.le_add_left N k)
  have sdy := hlim.seq_tendstoUniformlyOn (fun k => k + N) (tendsto_add_atTop_nat N)
  have hAN := a0q.seq_tendstoUniformlyOn (fun k => k + N) (tendsto_add_atTop_nat N)
  have hu := fun k => (htail k).1
  have hv := nEx hu sdy
  have awx := aem7
    hO hU hUc elU hc hC hD hu sdy hAN.uniformCauchySeqOn
    (fun k => (htail k).2.1) (fun k => (htail k).2.2.1)
    (fun k => (htail k).2.2.2.1) (fun k => (htail k).2.2.2.2.1)
    (fun k => (htail k).2.2.2.2.2.1) (fun k => (htail k).2.2.2.2.2.2.1)
    (fun k => (htail k).2.2.2.2.2.2.2) hφ hφc hφO hφ0 hφ1 hφU hdφ i
  have hUO : U ⊆ O := subset_closure.trans elU
  have hnorm := ((awx.sub (tendsto_const_nhds
    (x := c6H hU (hv.mono hUO) i))).norm).pow 2
  apply (tendsto_add_atTop_iff_nat N).mp
  convert hnorm using 1
  · funext k
    exact (nEB
      ((Poincare.Analysis.Sobolev.Weak.b0L
        hU ((hu k).mono hUO) (EuclideanSpace.single i 1)).mono_exponent le_top)
      ((Poincare.Analysis.Sobolev.Weak.b0L
        hU (hv.mono hUO) (EuclideanSpace.single i 1)).mono_exponent le_top)).symm
  · simp
end Poincare.Analysis.Elliptic
end
end
section
set_option backward.isDefEq.respectTransparency true
set_option autoImplicit true
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal ContDiff
open Poincare.Analysis.Sobolev.aOi
open Poincare.Analysis.Elliptic.Iteration
namespace Poincare.Analysis.Elliptic.aXR
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
def cND (a : E → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin d → E → ℝ) (V : Set E) (n : ℕ) (u : E → ℝ) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range (n + 1), avl 2 V 0 ((a3V a b)^[j] u)
theorem nEH
    (a : E → Matrix (Fin d) (Fin d) ℝ) (b : Fin d → E → ℝ)
    (V : Set E) {r s : ℕ} (hrs : r ≤ s) (u : E → ℝ) :
    cND a b V r u ≤ cND a b V s u := by
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.add_le_add_right hrs 1)) (fun _ _ _ => zero_le)
theorem aenQ
    (a : E → Matrix (Fin d) (Fin d) ℝ) (b : Fin d → E → ℝ)
    (V : Set E) (r : ℕ) (u : E → ℝ) :
    cND a b V r (a3V a b u) ≤
      cND a b V (r + 1) u := by
  unfold cND
  rw [Finset.sum_range_succ' (n := r + 1)]
  simp only [Function.iterate_succ_apply]
  exact le_self_add
theorem aenR
    (a : E → Matrix (Fin d) (Fin d) ℝ) (b : Fin d → E → ℝ)
    (V : Set E) (n : ℕ) (u : E → ℝ) :
    avl 2 V 0 u ≤ cND a b V n u := by
  have h := nEH a b V (Nat.zero_le n) u
  simpa [cND] using h
theorem sdC
    {a : E → Matrix (Fin d) (Fin d) ℝ} {b : Fin d → E → ℝ}
    (ha : ∀ i j, ContDiff ℝ ∞ (fun x => a x i j))
    (hb : ∀ i, ContDiff ℝ ∞ (b i)) {u : E → ℝ} (hu : ContDiff ℝ ∞ u) (n : ℕ) :
    ContDiff ℝ ∞ ((a3V a b)^[n] u) := by
  induction n with
  | zero => simpa using hu
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact kCK ha hb ih
theorem aenr
    {a : E → Matrix (Fin d) (Fin d) ℝ} {b : Fin d → E → ℝ}
    (ha : ∀ i j, ContDiff ℝ ∞ (fun x => a x i j))
    (hb : ∀ i, ContDiff ℝ ∞ (b i)) {V : Set E} (hVc : IsCompact (closure V))
    {u : E → ℝ} (hu : ContDiff ℝ ∞ u) (n : ℕ) :
    cND a b V n u ≠ ⊤ := by
  apply ENNReal.sum_ne_top.mpr
  intro j hj
  rw [elV]
  exact ((d1Y
    (sdC ha hb hu j).continuous hVc).mono_measure
      (Measure.restrict_mono subset_closure le_rfl)).eLpNorm_ne_top
theorem aenp [NeZero d]
    {Ω : Set E} (B : apg d Ω)
    (b : Fin d → E → ℝ) (hb : ∀ i, ContDiff ℝ ∞ (b i)) (n : ℕ)
    {V W : Set E} (hV : IsOpen V) (hVc : IsCompact (closure V)) (hVΩ : closure V ⊆ Ω)
    (hW : IsOpen W) (hWc : IsCompact (closure W)) (hWV : closure W ⊆ V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : E → ℝ}, ContDiff ℝ ∞ u →
      avl 2 W n u ≤ ENNReal.ofReal C * cND B.a b V n u := by
  induction n using Nat.strong_induction_on generalizing V W with
  | h n ih =>
      cases n with
      | zero =>
          refine ⟨1, zero_le_one, ?_⟩
          intro u hu
          simpa [cND] using
            jbi (subset_closure.trans hWV) 2 0 u
      | succ n =>
          cases n with
          | zero =>
              obtain ⟨C, hC, hbound⟩ := aenS B
                hV hVc (subset_closure.trans hVΩ) hW hWc hWV (giY B.a b)
                (kCL B.bxB hb)
              refine ⟨C, hC, ?_⟩
              intro u hu
              have hLu := kCK B.bxB hb hu
              have hmem := (d1Y hLu.neg.continuous hVc).mono_measure
                (Measure.restrict_mono subset_closure le_rfl)
              have heq : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
                  (∫ x in V, B.aT5 u φ x) =
                    ∫ x in V, (-a3V B.a b u x +
                      ∑ i, giY B.a b i x * aeK i u x) * φ x := by
                intro φ hφ hφc hφV
                rw [aenN B hV hu φ hφ hφc hφV]
                apply integral_congr_ae
                exact Eventually.of_forall fun x => by
                  change e7F B.a u x * φ x =
                    (-a3V B.a b u x +
                      ∑ i, giY B.a b i x * aeK i u x) * φ x
                  exact congrArg (fun z : ℝ => z * φ x)
                    (sdM b B.bxB hu x)
              have h := hbound hu hmem heq
              simpa [cND, Finset.sum_range_succ, sdN] using h
          | succ r =>
              obtain ⟨U, hU, hWU, hUV⟩ :=
                hWc.exists_isOpen_closure_subset (hV.mem_nhdsSet.mpr hWV)
              have hUc : IsCompact (closure U) :=
                hVc.of_isClosed_subset isClosed_closure (hUV.trans subset_closure)
              have hUΩ : closure U ⊆ Ω := hUV.trans (subset_closure.trans hVΩ)
              obtain ⟨H, hH, aCM⟩ :=
                aenT B r hU hUc hUΩ hW hWc hWU
              obtain ⟨D, hD, hsource⟩ :=
                aenP hU hUc B.a b B.bxB hb r
              obtain ⟨A, hA, yZ⟩ := ih r (by omega) hV hVc hVΩ hU hUc hUV
              obtain ⟨F, hF, jG⟩ := ih (r + 1) (by omega) hV hVc hVΩ hU hUc hUV
              refine ⟨H * (1 + D * (A + F)), by positivity, ?_⟩
              intro u hu
              let P := cND B.a b V (r + 2) u
              have hzero : avl 2 U 0 u ≤ P :=
                (jbi (subset_closure.trans hUV) 2 0 u).trans
                  (aenR B.a b V (r + 2) u)
              have hop : avl 2 U r (a3V B.a b u) ≤
                  ENNReal.ofReal A * P := by
                apply (yZ (kCK B.bxB hb hu)).trans
                apply mul_le_mul_of_nonneg_left _ zero_le
                exact (aenQ B.a b V r u).trans
                  (nEH B.a b V (by omega) u)
              have aenU : avl 2 U (r + 1) u ≤ ENNReal.ofReal F * P := by
                apply (jG hu).trans
                apply mul_le_mul_of_nonneg_left _ zero_le
                exact nEH B.a b V (by omega) u
              have hs : avl 2 U r (e7F B.a u) ≤
                  ENNReal.ofReal (D * (A + F)) * P := by
                apply (hsource hu).trans
                calc
                  _ ≤ ENNReal.ofReal D * (ENNReal.ofReal A * P + ENNReal.ofReal F * P) :=
                    mul_le_mul_of_nonneg_left (add_le_add hop aenU) zero_le
                  _ = _ := by
                    rw [ENNReal.ofReal_mul hD, ENNReal.ofReal_add hA hF]
                    ring
              have h := aCM hu (aenO B.bxB hu)
                (sdL hU B.bxB hu)
              apply h.trans
              calc
                _ ≤ ENNReal.ofReal H * (P + ENNReal.ofReal (D * (A + F)) * P) :=
                  mul_le_mul_of_nonneg_left (add_le_add hzero hs) zero_le
                _ = _ := by
                  rw [ENNReal.ofReal_mul hH,
                    ENNReal.ofReal_add zero_le_one (mul_nonneg hD (add_nonneg hA hF)),
                    ENNReal.ofReal_one]
                  ring
end Poincare.Analysis.Elliptic.aXR
end
end
section
set_option backward.isDefEq.respectTransparency true
set_option autoImplicit true
noncomputable section
namespace Poincare.ODE
open Set Metric
open scoped ContDiff _root_.Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem aexo
    {U : Set E} (hU : IsOpen U) {F : E → E} (hF : ContDiffOn ℝ ∞ F U)
    {α : ℝ → E} {T : ℝ} (hT : 0 ≤ T)
    (hα : ∀ t ∈ Icc 0 T, α t ∈ U ∧ HasDerivWithinAt α (F (α t)) (Icc 0 T) t) :
    ∃ δ > 0, ∃ γ : ℝ → E, γ 0 = α 0 ∧ EqOn γ α (Icc 0 T) ∧
      ∀ t ∈ Ioo (-δ) (T + δ), γ t ∈ U ∧ HasDerivAt γ (F (γ t)) t := by
  have aexp : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have cY9 : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  obtain ⟨Vl, δl, Φl, _, hxl, _, hδl, _, aexr, aexs, aext⟩ :=
    aOT.dNi hU hF (hα 0 aexp).1
  obtain ⟨Vr, δr, Φr, _, hxr, _, hδr, _, aexv, aexw, aexx⟩ :=
    aOT.dNi hU hF (hα T cY9).1
  let ε : ℝ := min δl δr / 2
  have hε : 0 < ε := half_pos (lt_min hδl hδr)
  have afIR : ε < δl := (half_lt_self (lt_min hδl hδr)).trans_le (min_le_left _ _)
  have afIS : ε < δr := (half_lt_self (lt_min hδl hδr)).trans_le (min_le_right _ _)
  let βl : ℝ → E := fun t => Φl (α 0, t)
  let βr : ℝ → E := fun t => Φr (α T, t - T)
  have kDf : βl 0 = α 0 := aexr (α 0) hxl
  have hβrT : βr T = α T := by simpa only [βr, sub_self] using aexv (α T) hxr
  have hβl : ∀ t ∈ Icc (-ε) 0, βl t ∈ U ∧ HasDerivAt βl (F (βl t)) t := by
    intro t ht
    have hr : t ∈ Ioo (-δl) δl := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact ⟨aexs _ hxl _ hr, aext _ hxl _ hr⟩
  have hβr : ∀ t ∈ Icc T (T + ε), βr t ∈ U ∧ HasDerivAt βr (F (βr t)) t := by
    intro t ht
    have hr : t - T ∈ Ioo (-δr) δr := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine ⟨aexw _ hxr _ hr, ?_⟩
    simpa only [βr, one_smul, Function.comp_def, id_eq] using
      (aexx _ hxr _ hr).scomp t ((hasDerivAt_id t).sub_const T)
  let η : ℝ → E := fun t => if t ≤ 0 then βl t else α t
  have hη : ∀ t ∈ Icc (-ε) T, η t ∈ U ∧
      HasDerivWithinAt η (F (η t)) (Icc (-ε) T) t := by
    have hd := nFX (by linarith : -ε ≤ 0) hT
      (fun t ht => (hβl t ht).2.hasDerivWithinAt)
      (fun t ht => (hα t ht).2) kDf.symm
    intro t ht
    refine ⟨?_, hd t ht⟩
    by_cases ht0 : t ≤ 0
    · simpa only [η, if_pos ht0] using (hβl t ⟨ht.1, ht0⟩).1
    · simpa only [η, if_neg ht0] using (hα t ⟨le_of_not_ge ht0, ht.2⟩).1
  have hηT : η T = α T := by
    by_cases ht0 : T ≤ 0
    · have hzero : T = 0 := le_antisymm ht0 hT
      subst T
      simpa only [η, if_pos le_rfl] using kDf
    · exact if_neg ht0
  let γ : ℝ → E := fun t => if t ≤ T then η t else βr t
  have hγ : ∀ t ∈ Icc (-ε) (T + ε), γ t ∈ U ∧
      HasDerivWithinAt γ (F (γ t)) (Icc (-ε) (T + ε)) t := by
    have hd := nFX (by linarith : -ε ≤ T)
      (by linarith : T ≤ T + ε) (fun t ht => (hη t ht).2)
      (fun t ht => (hβr t ht).2.hasDerivWithinAt) (hβrT.trans hηT.symm)
    intro t ht
    refine ⟨?_, hd t ht⟩
    by_cases htT : t ≤ T
    · simpa only [γ, if_pos htT] using (hη t ⟨ht.1, htT⟩).1
    · simpa only [γ, if_neg htT] using (hβr t ⟨le_of_not_ge htT, ht.2⟩).1
  refine ⟨ε, hε, γ, ?_, ?_, ?_⟩
  · simp only [γ, η, if_pos hT, if_pos le_rfl, kDf]
  · intro t ht
    change (if t ≤ T then η t else βr t) = α t
    rw [if_pos ht.2]
    by_cases ht0 : t ≤ 0
    · have aBR : t = 0 := le_antisymm ht0 ht.1
      subst t
      simpa only [η, if_pos le_rfl] using kDf
    · exact if_neg ht0
  · intro t ht
    exact ⟨(hγ t (Ioo_subset_Icc_self ht)).1,
      (hγ t (Ioo_subset_Icc_self ht)).2.hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩
end Poincare.ODE
end
end
section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace Poincare.Analysis.acI.aq7.Canonical
variable {n : ℕ} {U : Set (l9 n)}
private theorem d1G (hU : IsOpen U) {f : l9 n → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (i : Fin n) :
    ContDiffOn ℝ ∞ (wW i f) U :=
  (hf.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
private theorem i9J (hU : IsOpen U) {f g : l9 n → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    {z : l9 n} (hz : z ∈ U) (i : Fin n) :
    wW i (fun y => f y * g y) z =
      wW i f z * g z + f z * wW i g z := by
  rw [wW, fderiv_fun_mul
    ((hf.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))
    ((hg.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))]
  simp only [add_apply, smul_apply, smul_eq_mul, wW]
  ring
private theorem r9k (hU : IsOpen U) {f : Fin n → l9 n → ℝ}
    (hf : ∀ j, ContDiffOn ℝ ∞ (f j) U) {z : l9 n}
    (hz : z ∈ U) (i : Fin n) :
    wW i (fun y => ∑ j, f j y) z = ∑ j, wW i (f j) z := by
  rw [wW, fderiv_fun_sum (fun j _ =>
    ((hf j).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))]
  simp only [ContinuousLinearMap.sum_apply, wW]
private theorem r9l (hU : IsOpen U) {f g : l9 n → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    {z : l9 n} (hz : z ∈ U) (i : Fin n) :
    wW i (fun y => f y - g y) z =
      wW i f z - wW i g z := by
  rw [wW, fderiv_fun_sub
    ((hf.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))
    ((hg.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))]
  rfl
private theorem r9m (hU : IsOpen U) {f g : l9 n → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    {z : l9 n} (hz : z ∈ U) (i : Fin n) :
    wW i (fun y => f y + g y) z =
      wW i f z + wW i g z := by
  rw [wW, fderiv_fun_add
    ((hf.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))
    ((hg.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))]
  rfl
private theorem ad2S (hU : IsOpen U) {f g : l9 n → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    {z : l9 n} (hz : z ∈ U) (i j : Fin n) :
    wW i (wW j (fun y => f y * g y)) z =
      wW i (wW j f) z * g z +
      wW j f z * wW i g z +
      wW i f z * wW j g z +
      f z * wW i (wW j g) z := by
  have heq : wW j (fun y => f y * g y) =ᶠ[𝓝 z]
      (fun y => wW j f y * g y + f y * wW j g y) := by
    filter_upwards [hU.mem_nhds hz] with y hy
    exact i9J hU hf hg hy j
  change fderiv ℝ _ z _ = _
  rw [heq.fderiv_eq]
  change wW i (fun y => wW j f y * g y +
    f y * wW j g y) z = _
  rw [r9m hU ((d1G hU hf j).mul hg) (hf.mul (d1G hU hg j)) hz,
    i9J hU (d1G hU hf j) hg hz,
    i9J hU hf (d1G hU hg j) hz]
  ring
theorem ad2T (hU : IsOpen U)
    {a : Fin n → Fin n → l9 n → ℝ} {b : Fin n → l9 n → ℝ}
    (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) U)
    (hb : ∀ i, ContDiffOn ℝ ∞ (b i) U)
    {w : l9 n → ℝ} (hw : ContDiffOn ℝ ∞ w U)
    {z : l9 n} (hz : z ∈ U) :
    (dDB a b).operator w z = ait w z +
      ∑ i, wW i (fun y => b i y * w y -
        ∑ j, wW j (fun v => a i j v * w v) y) z := by
  have hsum (i : Fin n) : ContDiffOn ℝ ∞
      (fun y => ∑ j, wW j (fun v => a i j v * w v) y) U :=
    ContDiffOn.sum (fun j _ => d1G hU ((ha i j).mul hw) j)
  have aqc (i) := r9l hU ((hb i).mul hw) (hsum i) hz i
  have hds (i) := r9k hU (fun j => d1G hU ((ha i j).mul hw) j) hz i
  have hd (i) := r9l hU (hb i)
    (ContDiffOn.sum (s := Finset.univ) (fun j _ =>
      (d1G hU (ha i j) j).add (d1G hU (ha j i) j))) hz i
  have hdd (i) := r9k hU (fun j =>
    (d1G hU (ha i j) j).add (d1G hU (ha j i) j)) hz i
  have mD : (∑ i, ∑ j, wW i (a i j) z * wW j w z) =
      ∑ i, ∑ j, wW j (a j i) z * wW i w z :=
    Finset.sum_comm
  have kJ : (∑ i, ∑ j, wW i (wW j (a j i)) z) =
      ∑ i, ∑ j, wW j (wW i (a i j)) z :=
    Finset.sum_comm
  have r9n := congrArg (fun r : ℝ => r * w z) kJ
  simp only [Finset.sum_mul] at r9n
  simp only [Coefficients.operator, dDB, aqc, hds, hd, hdd,
    r9m hU (d1G hU (ha _ _) _) (d1G hU (ha _ _) _) hz,
    i9J hU (hb _) hw hz, ad2S hU (ha _ _) hw hz]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_mul, sub_mul, add_mul]
  rw [mD, r9n]
  ring
theorem wl2 (hU : IsOpen U)
    {a : Fin n → Fin n → l9 n → ℝ} {b : Fin n → l9 n → ℝ}
    (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) U)
    (hb : ∀ i, ContDiffOn ℝ ∞ (b i) U)
    {ρ u : l9 n → ℝ} (hρ : ContDiffOn ℝ ∞ ρ U)
    (hu : ContDiffOn ℝ ∞ u U)
    (bqz : ∀ z ∈ U, ∀ i,
      b i z * ρ z = ∑ j, wW j (fun y => a i j y * ρ y) z)
    {z : l9 n} (hz : z ∈ U) :
    (dDB a b).operator (fun y => ρ y * u y) z =
      ait (fun y => ρ y * u y) z -
      ∑ i, wW i (fun y => ∑ j, ρ y * a i j y * wW j u y) z := by
  rw [ad2T hU ha hb (hρ.mul hu) hz]
  have aqc (i) : (fun y => b i y * (ρ y * u y) -
      ∑ j, wW j (fun v => a i j v * (ρ v * u v)) y) =ᶠ[𝓝 z]
      (fun y => -(∑ j, ρ y * a i j y * wW j u y)) := by
    filter_upwards [hU.mem_nhds hz] with y hy
    have hprod (j) : wW j (fun v => a i j v * (ρ v * u v)) y =
        wW j (fun v => a i j v * ρ v) y * u y +
          ρ y * a i j y * wW j u y := by
      simp_rw [← mul_assoc]
      rw [i9J hU ((ha i j).mul hρ) hu hy]
      ring
    simp only [hprod]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← bqz y hy i]
    ring
  have hd (i) : wW i (fun y => b i y * (ρ y * u y) -
      ∑ j, wW j (fun v => a i j v * (ρ v * u v)) y) z =
      -wW i (fun y => ∑ j, ρ y * a i j y * wW j u y) z := by
    change fderiv ℝ _ z _ = _
    rw [(aqc i).fderiv_eq, fderiv_fun_neg]
    rfl
  simp only [hd]
  simp only [Finset.sum_neg_distrib, sub_eq_add_neg]
end Poincare.Analysis.acI.aq7.Canonical
end
end
section
noncomputable section
open Set
open scoped ContDiff
namespace Poincare.Analysis.acI.aq7.Canonical
variable {n : ℕ}
def dDC
    (a : Fin n → Fin n → l9 n → ℝ) (b : Fin n → l9 n → ℝ)
    (φ : l9 n → ℝ) (z : l9 n) : ℝ :=
  -ait φ z - (∑ i, ∑ j, a i j z * wW j (wW i φ) z) -
    ∑ i, b i z * wW i φ z
theorem yCe
    (a : Fin n → Fin n → l9 n → ℝ) (b : Fin n → l9 n → ℝ)
    {φ ψ : l9 n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) :
    dDC a b (fun z => φ z + ψ z) =
      fun z => dDC a b φ z + dDC a b ψ z := by
  have hs (i) : wW i (fun z => φ z + ψ z) =
      fun z => wW i φ z + wW i ψ z := by
    funext z
    simp only [wW, fderiv_fun_add (hφ.differentiable (by simp) z)
      (hψ.differentiable (by simp) z), add_apply]
  have hss (i j) (z) : wW j (wW i (fun y => φ y + ψ y)) z =
      wW j (wW i φ) z + wW j (wW i ψ) z := by
    rw [hs]
    have hdφ : ContDiff ℝ ∞ (wW i φ) :=
      (hφ.fderiv_right (by simp)).clm_apply contDiff_const
    have hdψ : ContDiff ℝ ∞ (wW i ψ) :=
      (hψ.fderiv_right (by simp)).clm_apply contDiff_const
    change fderiv ℝ (fun y => wW i φ y + wW i ψ y) z
      (ajA j) = _
    rw [fderiv_fun_add (hdφ.differentiable (by simp) z)
      (hdψ.differentiable (by simp) z)]
    rfl
  have ht (z) : ait (fun y => φ y + ψ y) z = ait φ z + ait ψ z := by
    simp only [ait, fderiv_fun_add (hφ.differentiable (by simp) z)
      (hψ.differentiable (by simp) z), add_apply]
  funext z
  simp only [dDC, ht, hss]
  simp only [hs, mul_add, Finset.sum_add_distrib]
  ring
theorem phe
    (a : Fin n → Fin n → l9 n → ℝ) (b : Fin n → l9 n → ℝ)
    (φ : l9 n → ℝ) {z : l9 n} (hz : z ∉ tsupport φ) :
    dDC a b φ z = 0 := by
  have ht : ait φ z = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hz (tsupport_fderiv_apply_subset ℝ (0, 1) h))
  have hs (i) : wW i φ z = 0 :=
    image_eq_zero_of_notMem_tsupport
      (fun h => hz (tsupport_fderiv_apply_subset ℝ (ajA i) h))
  have hss (i j) : wW j (wW i φ) z = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hz
      (tsupport_fderiv_apply_subset ℝ (ajA i)
        (tsupport_fderiv_apply_subset ℝ (ajA j) h)))
  simp only [dDC, ht, hs, hss, mul_zero, Finset.sum_const_zero,
    neg_zero, sub_zero]
end Poincare.Analysis.acI.aq7.Canonical
end
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff
namespace PoincareMT
section Integral
variable {n : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [T3Space M] [T3Space N]
  [MeasurableSpace M] [BorelSpace M] [MeasurableSpace N] [BorelSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ M] [IsManifold (𝓡 n) ∞ N]
  {g : RiemannianMetric n M} {h : RiemannianMetric n N}
theorem RiemannianMetric.nM9
    (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    (e : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N) {a : ℝ} (ha : 0 < a)
    (d7 : ∀ (x : M) (v w : TangentSpace (𝓡 n) x),
      h.inner (e x) (mfderiv (𝓡 n) (𝓡 n) e x v)
        (mfderiv (𝓡 n) (𝓡 n) e x w) = a * g.inner x v w)
    (K : M → ℝ) (s : Set M) :
    (∫ y in e '' s, a⁻¹ * K (e.symm y) ∂h.e6) =
      (Real.sqrt a) ^ n / a * ∫ x in s, K x ∂g.e6 := by
  let G := ac3 g a ha
  have hm (x : M) (v w : TangentSpace (𝓡 n) x) :
      G.inner x v w = h.inner (e x)
        (mfderiv (𝓡 n) (𝓡 n) e x v) (mfderiv (𝓡 n) (𝓡 n) e x w) :=
    (d7 x v w).symm
  have a49 := G.dLZ h e hm
  have hp := G.eG6 h e.toEquiv a49
  change MeasurePreserving e G.e6 h.e6 at hp
  have hemb : MeasurableEmbedding e :=
    e.toHomeomorph.isClosedEmbedding.measurableEmbedding
  rw [hp.setIntegral_image_emb hemb]
  simp only [e.symm_apply_apply, G, djz, Measure.restrict_smul,
    integral_smul_measure, integral_const_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg a), smul_eq_mul]
  rw [div_eq_mul_inv]
  ring
theorem aO.sss
    (D : aO g) (D' : aO h) (hn : 2 ≤ n)
    (e : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N) {a : ℝ} (ha : 1 ≤ a)
    (d7 : ∀ (x : M) (v w : TangentSpace (𝓡 n) x),
      h.inner (e x) (mfderiv (𝓡 n) (𝓡 n) e x v)
        (mfderiv (𝓡 n) (𝓡 n) e x w) = a * g.inner x v w)
    (K : M → ℝ) (hK : ∀ x, 0 ≤ K x) (s t : Set M) :
    ((∫ x in s, max 0 (D.aF x) ∂g.e6) /
      (1 + ∫ x in t, K x ∂g.e6)) ≤
    ((∫ y in e '' s, max 0 (D'.aF y) ∂h.e6) /
      (1 + ∫ y in e '' t, a⁻¹ * K (e.symm y) ∂h.e6)) := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  rw [D.nMu D' e ha0 d7,
    g.nM9 h e ha0 d7]
  have xg : (Real.sqrt a) ^ n / a = (Real.sqrt a) ^ (n - 2) := by
    rw [pow_sub₀ (Real.sqrt a) (Real.sqrt_pos.mpr ha0).ne' hn, Real.sq_sqrt ha0.le,
      div_eq_mul_inv]
  rw [xg]
  have hA : 0 ≤ ∫ x in s, max 0 (D.aF x) ∂g.e6 :=
    integral_nonneg (fun x => le_max_left _ _)
  have hB : 0 ≤ ∫ x in t, K x ∂g.e6 := integral_nonneg hK
  have hF : 1 ≤ (Real.sqrt a) ^ (n - 2) := one_le_pow₀ (Real.one_le_sqrt.mpr ha)
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [mul_nonneg hA (sub_nonneg.mpr hF)]
end Integral
end PoincareMT
end
section
open Set MeasureTheory PoincareMT
open scoped Manifold ContDiff Bundle
theorem PoincareMT.RiemannianMetric.syt
    {n : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [T3Space M] [T3Space N] [MeasurableSpace M] [BorelSpace M]
    [MeasurableSpace N] [BorelSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ M] [IsManifold (𝓡 n) ∞ N]
    (g : PoincareMT.RiemannianMetric n M) (h : PoincareMT.RiemannianMetric n N)
    (e : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N)
    (hm : ∀ (x : M) (v w : TangentSpace (𝓡 n) x),
      g.inner x v w = h.inner (e x) (mfderiv (𝓡 n) (𝓡 n) e x v)
        (mfderiv (𝓡 n) (𝓡 n) e x w))
    (K : M → ℝ) (hKc : Continuous K) (hK : ∀ x, 0≤K x)
    (hsec : ∀ x (v w : TangentSpace (𝓡 n) x),
      -K x ≤ g.abj.oH x v w) {C L : ℝ}
    (hbound : ∀ p : N,
      let hC := h.aFF p
      ∀ E : Poincare.atD (EuclideanSpace ℝ (Fin n)) p → ℝ,
      Continuous E → (∀ x, 0≤E x) →
      (∀ x (v w : TangentSpace (𝓡 n) x),
        -E x ≤ hC.abj.oH x v w) →
      (∫ x, max 0 (hC.abj.aF x) ∂hC.e6) ≤
        C*(L+∫ x, E x ∂hC.e6)) (p : M) :
    (∫ x, max 0 ((g.aFF p).abj.aF x)
      ∂(g.aFF p).e6) ≤
      C*(L+∫ x, K x ∂(g.aFF p).e6) := by
  let E := Poincare.eG5 e p
  let gC := g.aFF p
  let hC := h.aFF (e p)
  let Kc : Poincare.atD (EuclideanSpace ℝ (Fin n)) p → ℝ :=
    fun x => K x
  have ad5 := g.nMJ h e hm p
  have syD (x : Poincare.atD (EuclideanSpace ℝ (Fin n)) p)
      (v w : TangentSpace (𝓡 n) x) :
      -Kc x ≤ gC.abj.oH x v w := by
    rw [RiemannianMetric.gkH g g.abj]
    exact hsec x _ _
  have syE := gC.abj.g6E
    hC.abj E (a := 1) (by norm_num)
    (fun x v w => by simpa only [one_mul] using (ad5.1 x v w).symm) syD
  have hb := hbound (e p) (Kc ∘ E.symm)
    ((hKc.comp continuous_subtype_val).comp E.symm.contMDiff.continuous)
    (fun x => hK (E.symm x))
    (by simpa only [inv_one, one_mul, Function.comp_apply] using syE)
  rw [ad5.2.2.2.2.2 (fun z => max 0 z), ad5.2.2.2.2.1 Kc]
  exact hb
end
section
open Set Function Filter TopologicalSpace MeasureTheory
open Poincare.Geometry.Manifold.aEk
open scoped Manifold ContDiff Bundle Topology
universe u
theorem PoincareMT.sw4
    (n m k : ℕ) (hdim : n = m+k) (δ H η C : ℝ)
    (hbound : ∀ (N : Type u) [TopologicalSpace N] [T3Space N]
      [MeasurableSpace N] [BorelSpace N]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
      [ConnectedSpace N],
      PoincareMT.dxd n m k hdim N δ H η C)
    (M : Type u) [TopologicalSpace M] [T3Space M]
    [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] :
    PoincareMT.dxd n m k hdim M δ H η C := by
  classical
  subst n
  intro g D hc hsec f h hf hh U hunit hpair mD aJw agQ F hF hreg c
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m+k))) = m+k) :=
    ⟨finrank_euclideanSpace_fin⟩
  let := ajb (m := m) hF U hreg c
  let := akU (m := m) hF U hreg c
  let L := afj F U c
  let incl := abe F U c
  let gL : PoincareMT.RiemannianMetric m L :=
    PoincareMT.RiemannianMetric.Induced.aOU g incl
      (aF1 (m := m) hF U hreg c)
      (bRL (m := m) hF U hreg c)
  dsimp only
  intro hcompact hconnected hcomplete hdiam adr K hK b4k cee
  let : CompactSpace L := hcompact
  let : ConnectedSpace L := hconnected
  let z₀ : L := Classical.choice (inferInstance : Nonempty L)
  let W := Poincare.atD (EuclideanSpace ℝ (Fin (m+k))) (incl z₀)
  let gW := g.aFF (incl z₀)
  let DW := gW.abj
  have hval : ContMDiff (𝓡 (m+k)) (𝓡 (m+k)) ∞ (Subtype.val : W → M) :=
    contMDiff_subtype_val
  let V : Opens W := ⟨Subtype.val ⁻¹' (U : Set M), U.isOpen.preimage continuous_subtype_val⟩
  let fw := fun i => f i ∘ (Subtype.val : W → M)
  let hw := fun i => h i ∘ (Subtype.val : W → M)
  let FW := F ∘ (Subtype.val : W → M)
  have hfw : ∀ i, ContMDiff (𝓡 (m+k)) 𝓘(ℝ,ℝ) ∞ (fw i) :=
    fun i => (hf i).comp contMDiff_subtype_val
  have hhw : ∀ i, ContMDiff (𝓡 (m+k)) 𝓘(ℝ,ℝ) ∞ (hw i) :=
    fun i => (hh i).comp contMDiff_subtype_val
  have hFW : ContMDiff (𝓡 (m+k)) 𝓘(ℝ,Fin k → ℝ) ∞ FW :=
    hF.comp contMDiff_subtype_val
  have cOa : ∀ x ∈ V, Surjective
      (mfderiv (𝓡 (m+k)) 𝓘(ℝ,Fin k → ℝ) FW x) := by
    intro x hx
    change Surjective (mfderiv (𝓡 (m+k)) 𝓘(ℝ,Fin k → ℝ) (fun y : W => F y) x)
    rw [Poincare.Geometry.Manifold.ahV.djr W F
      ((hF (x : M)).mdifferentiableAt (by simp))]
    exact hreg x hx
  have aRG (x : L) : incl x ∈ W := by
    exact (aF1 (m := m) hF U hreg c).continuous.mapsTo_connectedComponent
      z₀ (by simp)
  have hinv (x : W) : (mfderiv (𝓡 (m+k)) (𝓡 (m+k)) (Subtype.val : W → M) x).IsInvertible := by
    rw [Poincare.Geometry.Manifold.ahV.a6g]
    exact ⟨ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin (m+k))), rfl⟩
  have glf (x : W) (v w : TangentSpace (𝓡 (m+k)) x) :
      gW.inner x v w = g.inner (x : M) v w := by
    change g.inner (x : M)
      (mfderiv (𝓡 (m+k)) (𝓡 (m+k)) (Subtype.val : W → M) x v)
      (mfderiv (𝓡 (m+k)) (𝓡 (m+k)) (Subtype.val : W → M) x w) = _
    rw [Poincare.Geometry.Manifold.ahV.a6g]
    rfl
  have oR (u : M → ℝ) (hu : ContMDiff (𝓡 (m+k)) 𝓘(ℝ,ℝ) ∞ u) (x : W) :
      DW.gradient (u ∘ Subtype.val) x = D.gradient u (x : M) := by
    have hp : mfderiv (𝓡 (m+k)) (𝓡 (m+k)) (Subtype.val : W → M) x
        (DW.gradient (u ∘ Subtype.val) x) = D.gradient u (x : M) := by
      rw [DW.cX1 D
        (hval.mdifferentiable (by simp) x)
        (hu.mdifferentiable (by simp) x) (hinv x) (fun _ _ => rfl)]
      exact (hinv x).self_apply_inverse _
    rw [Poincare.Geometry.Manifold.ahV.a6g] at hp
    exact hp
  have nOr (u : M → ℝ) (hu : ContMDiff (𝓡 (m+k)) 𝓘(ℝ,ℝ) ∞ u)
      (x : W) (v w : TangentSpace (𝓡 (m+k)) x) :
      DW.k8 (u ∘ Subtype.val) x v w = D.k8 u (x : M) v w := by
    have ht := DW.cx3 D (hval x)
      (Eventually.of_forall hinv) (Eventually.of_forall (fun _ _ _ => rfl))
      (hu (x : M)) v w
    rw [Poincare.Geometry.Manifold.ahV.a6g] at ht
    exact ht
  let := ajb (m := m) hFW V cOa c
  let := akU (m := m) hFW V cOa c
  let LW := afj FW V c
  let eHs := abe FW V c
  let gLW := gW.aoz hFW V cOa c
  let e₀ : L ≃ LW :=
    { toFun := fun x => ⟨⟨⟨x.1.1, aRG x⟩, x.1.2⟩, x.2⟩
      invFun := fun x => ⟨⟨x.1.1.1, x.1.2⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e : L ≃ₘ⟮𝓡 m,𝓡 m⟯ LW :=
    { e₀ with
      contMDiff_toFun := by
        intro x
        apply (dwY (m := m) hFW c V cOa e₀ x).mpr
        apply (ContMDiffAt.subtypeVal_comp_iff W (eHs ∘ e₀) x).mp
        exact aF1 (m := m) hF U hreg c x
      contMDiff_invFun := by
        intro x
        apply (dwY (m := m) hF c U hreg e₀.symm x).mpr
        exact (contMDiff_subtype_val.comp
          (aF1 (m := m) hFW V cOa c)) x }
  have d7 (x : L) (v w : TangentSpace (𝓡 m) x) :
      gL.inner x v w = gLW.inner (e x)
        (mfderiv (𝓡 m) (𝓡 m) e x v) (mfderiv (𝓡 m) (𝓡 m) e x w) := by
    have hcomp := mfderiv_comp x
      ((contMDiff_subtype_val.comp (aF1 (m := m) hFW V cOa c)).mdifferentiable
        (by simp) (e x))
      (e.contMDiff.mdifferentiable (by simp) x)
    have hcomp' := mfderiv_comp (e x)
      (hval.mdifferentiable (by simp) (eHs (e x)))
      ((aF1 (m := m) hFW V cOa c).mdifferentiable (by simp) (e x))
    rw [Poincare.Geometry.Manifold.ahV.a6g] at hcomp'
    change mfderiv (𝓡 m) (𝓡 (m+k)) (Subtype.val ∘ eHs) (e x) =
      mfderiv (𝓡 m) (𝓡 (m+k)) eHs (e x) at hcomp'
    rw [hcomp'] at hcomp
    change mfderiv (𝓡 m) (𝓡 (m+k)) incl x =
      (mfderiv (𝓡 m) (𝓡 (m+k)) eHs (e x)).comp
        (mfderiv (𝓡 m) (𝓡 m) e x) at hcomp
    change g.inner (incl x)
      (mfderiv (𝓡 m) (𝓡 (m+k)) incl x v)
      (mfderiv (𝓡 m) (𝓡 (m+k)) incl x w) = _
    change _ = gW.inner (eHs (e x))
      (mfderiv (𝓡 m) (𝓡 (m+k)) eHs (e x)
        (mfderiv (𝓡 m) (𝓡 m) e x v))
      (mfderiv (𝓡 m) (𝓡 (m+k)) eHs (e x)
        (mfderiv (𝓡 m) (𝓡 m) e x w))
    rw [glf, hcomp]
    rfl
  have hnorm (u : M → ℝ) (hu : ContMDiff (𝓡 (m+k)) 𝓘(ℝ,ℝ) ∞ u) (x : W) :
      gW.cV x (DW.gradient (u ∘ Subtype.val) x) =
        g.cV (x : M) (D.gradient u (x : M)) := by
    unfold PoincareMT.RiemannianMetric.cV
    rw [glf, oR u hu]
  have kHx : ∀ x ∈ V, ∀ i,
      gW.cV x (DW.gradient (fw i) x) ≤ 1 ∧
      gW.cV x (DW.gradient (hw i) x) ≤ 1 := by
    intro x hx i
    dsimp only [fw, hw]
    rw [hnorm (f i) (hf i) x, hnorm (h i) (hh i) x]
    exact hunit x hx i
  have sw5 : ∀ x ∈ V, ∀ i,
      gW.inner x (DW.gradient (fw i) x) (DW.gradient (hw i) x) ≤ -1+2*δ := by
    intro x hx i
    dsimp only [fw, hw]
    rw [glf, oR (f i) (hf i) x, oR (h i) (hh i) x]
    exact hpair x hx i
  have g6Z : ∀ x ∈ V, ∀ i j, i ≠ j →
      |gW.inner x (DW.gradient (fw i) x) (DW.gradient (fw j) x)| ≤ δ ∧
      |gW.inner x (DW.gradient (fw i) x) (DW.gradient (hw j) x)| ≤ δ ∧
      |gW.inner x (DW.gradient (hw i) x) (DW.gradient (fw j) x)| ≤ δ ∧
      |gW.inner x (DW.gradient (hw i) x) (DW.gradient (hw j) x)| ≤ δ := by
    intro x hx i j hij
    dsimp only [fw, hw]
    simp only [glf]
    rw [oR (f i) (hf i) x, oR (h i) (hh i) x,
      oR (f j) (hf j) x, oR (h j) (hh j) x]
    exact mD x hx i j hij
  have sw6 : ∀ x ∈ V, ∀ i j, i ≠ j →
      gW.inner x (DW.gradient (fw i) x) (DW.gradient (fw j) x) ≤ 0 := by
    intro x hx i j hij
    dsimp only [fw]
    rw [glf, oR (f i) (hf i) x, oR (f j) (hf j) x]
    exact aJw x hx i j hij
  have sw7 : ∀ x ∈ V, ∀ i v,
      DW.k8 (fw i) x v v ≤ H * gW.inner x v v ∧
      DW.k8 (hw i) x v v ≤ H * gW.inner x v v := by
    intro x hx i v
    dsimp only [fw, hw]
    rw [nOr (f i) (hf i) x, nOr (h i) (hh i) x, glf]
    exact agQ x hx i v
  have hcW : PoincareMT.mC gW :=
    g.jex hc (incl z₀)
  have sw8 : ∀ x (v w : TangentSpace (𝓡 (m+k)) x),
      -1 ≤ DW.oH x v w := by
    intro x v w
    rw [g.gkH D]
    exact hsec _ _ _
  let : CompactSpace LW := e.toHomeomorph.compactSpace
  let : ConnectedSpace LW := e.surjective.connectedSpace e.contMDiff.continuous
  have sw9 : PoincareMT.mC gLW := by
    unfold PoincareMT.mC
    infer_instance
  have hdist := gL.dLZ gLW e d7
  have sxa : ∀ x y : LW, gLW.edist x y ≤ 1 := by
    intro x y
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    exact (hdist x y).trans_le (hdiam x y)
  have sxb (x y : W) : gW.edist x y = g.edist (x : M) (y : M) :=
    PoincareMT.RiemannianMetric.dw7 isClosed_connectedComponent
      g gW (fun _ _ _ => rfl) x y
  have sxc : ∀ x : LW, ∀ y : W,
      gW.edist (eHs x) y ≤ ENNReal.ofReal η → y ∈ V := by
    intro x y hy
    obtain ⟨x, rfl⟩ := e.surjective x
    rw [sxb] at hy
    exact adr x y hy
  let KW : LW → ℝ := K ∘ e.symm
  have hKW : Continuous KW := hK.comp e.symm.contMDiff.continuous
  have sxd : ∀ x, 0 ≤ KW x := fun x => b4k (e.symm x)
  have sxe : ∀ x (v w : TangentSpace (𝓡 m) x),
      -KW x ≤ gLW.abj.oH x v w := by
    have ht := gL.abj.g6E
      gLW.abj e (by norm_num : (0:ℝ) < 1)
      (fun x v w => by simpa only [one_mul] using (d7 x v w).symm) cee
    intro x v w
    have ht' := ht x v w
    rw [inv_one, one_mul] at ht'
    exact ht'
  have hb := hbound W gW DW hcW sw8 fw hw hfw hhw V kHx sw5 g6Z
    sw6 sw7 cOa c (show CompactSpace LW from inferInstance)
    (show ConnectedSpace LW from inferInstance) sw9 sxa sxc
    KW hKW sxd sxe
  have hs := gL.abj.kGm
    gLW.abj e d7 (fun s => max 0 s)
  have hi : (∫ x, K x ∂gL.e6) = ∫ y, KW y ∂gLW.e6 := by
    have ht := gL.gkz gLW e.toEquiv hdist KW
    exact ht
  change (∫ x, max 0 (gL.abj.aF x) ∂gL.e6) ≤
    C * (1 + ∫ x, K x ∂gL.e6)
  rw [hs, hi]
  exact hb
end
section
open Set Function TopologicalSpace MeasureTheory
open Poincare.Geometry.Manifold.aEk
open scoped Manifold ContDiff Topology
theorem PoincareMT.RiemannianMetric.swE
    {m k : ℕ} {M : Type*} [TopologicalSpace M] [T3Space M]
    [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m + k))) M]
    [IsManifold (𝓡 (m + k)) ∞ M]
    (g : PoincareMT.RiemannianMetric (m + k) M)
    {f : M → Fin k → ℝ} (hf : ContMDiff (𝓡 (m + k)) 𝓘(ℝ, Fin k → ℝ) ∞ f)
    (U : Opens M) (hreg : ∀ x ∈ U, Function.Surjective
      (mfderiv (𝓡 (m + k)) 𝓘(ℝ, Fin k → ℝ) f x)) (c : Fin k → ℝ) :
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + k))) = m + k) :=
      ⟨finrank_euclideanSpace_fin⟩
    letI := ajb (m := m) hf U hreg c
    letI := akU (m := m) hf U hreg c
    let L := afj f U c
    let incl := abe f U c
    let gL := g.aoz hf U hreg c
    ∀ (p : L) (V : Opens M), (V : Set M) ⊆ U →
      incl ⁻¹' (V : Set M) = connectedComponent p →
      ∀ a2w : ∀ x ∈ V, Function.Surjective
        (mfderiv (𝓡 (m + k)) 𝓘(ℝ, Fin k → ℝ) f x),
        letI := ajb (m := m) hf V a2w c
        letI := akU (m := m) hf V a2w c
        let C := Poincare.atD (EuclideanSpace ℝ (Fin m)) p
        let gC := gL.aFF p
        let gV := g.aoz hf V a2w c
        ∃ e : C ≃ₘ⟮𝓡 m, 𝓡 m⟯ afj f V c,
          (∀ x : C, abe f V c (e x) = incl x.val) ∧
          ConnectedSpace (afj f V c) ∧
          (IsCompact (connectedComponent p) → CompactSpace (afj f V c)) ∧
          (∀ (x : C) (v w : TangentSpace (𝓡 m) x),
            gV.inner (e x) (mfderiv (𝓡 m) (𝓡 m) e x v)
              (mfderiv (𝓡 m) (𝓡 m) e x w) = gC.inner x v w) ∧
          (∀ x y : C, gV.edist (e x) (e y) = gC.edist x y) ∧
          MeasurePreserving e gC.e6 gV.e6 ∧
          (∀ x : C, gC.abj.aF x =
            gV.abj.aF (e x)) ∧
          ∀ F : afj f V c → ℝ,
            (∫ x, F (e x) ∂gC.e6) = ∫ y, F y ∂gV.e6 := by
  classical
  dsimp only
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + k))) = m + k) :=
    ⟨finrank_euclideanSpace_fin⟩
  let := ajb (m := m) hf U hreg c
  let := akU (m := m) hf U hreg c
  let L := afj f U c
  let incl := abe f U c
  let gL := g.aoz hf U hreg c
  intro p V hVU hVC a2w
  let C := Poincare.atD (EuclideanSpace ℝ (Fin m)) p
  obtain ⟨V₀, kHp, nOf, d2N, e₀, he₀, _, _, hm₀, hd₀, _⟩ :=
    g.swF hf U hreg c p
  let := ajb (m := m) hf V₀ d2N c
  let := akU (m := m) hf V₀ d2N c
  let := ajb (m := m) hf V a2w c
  let := akU (m := m) hf V a2w c
  have aap : ∀ x, (x ∈ V₀ ∧ f x = c) ↔ (x ∈ V ∧ f x = c) := by
    intro x
    constructor
    · rintro ⟨hx, hfx⟩
      let y : L := ⟨⟨x, kHp hx⟩, hfx⟩
      have hy : y ∈ connectedComponent p := by rw [← nOf]; exact hx
      refine ⟨?_, hfx⟩
      have : y ∈ incl ⁻¹' (V : Set M) := by rw [hVC]; exact hy
      exact this
    · rintro ⟨hx, hfx⟩
      let y : L := ⟨⟨x, hVU hx⟩, hfx⟩
      have hy : y ∈ connectedComponent p := by rw [← hVC]; exact hx
      refine ⟨?_, hfx⟩
      have : y ∈ incl ⁻¹' (V₀ : Set M) := by rw [nOf]; exact hy
      exact this
  let e₁ := eG4 (m := m) hf hf d2N a2w aap
  let e := e₀.trans e₁
  let gC := gL.aFF p
  let gV := g.aoz hf V a2w c
  have hincl (x : C) : abe f V c (e x) = incl x.val := he₀ x
  have d7 (x : C) (v w : TangentSpace (𝓡 m) x) :
      gV.inner (e x) (mfderiv (𝓡 m) (𝓡 m) e x v)
        (mfderiv (𝓡 m) (𝓡 m) e x w) = gC.inner x v w := by
    have hcomp := mfderiv_comp x
      (e₁.contMDiff.mdifferentiable (by simp) (e₀ x))
      (e₀.contMDiff.mdifferentiable (by simp) x)
    change mfderiv (𝓡 m) (𝓡 m) e x = _ at hcomp
    rw [hcomp]
    change gV.inner (e₁ (e₀ x))
      (mfderiv (𝓡 m) (𝓡 m) e₁ (e₀ x) (mfderiv (𝓡 m) (𝓡 m) e₀ x v))
      (mfderiv (𝓡 m) (𝓡 m) e₁ (e₀ x) (mfderiv (𝓡 m) (𝓡 m) e₀ x w)) = _
    have hm₁ := g.kHq hf hf d2N a2w aap
      (e₀ x) (mfderiv (𝓡 m) (𝓡 m) e₀ x v) (mfderiv (𝓡 m) (𝓡 m) e₀ x w)
    exact hm₁.symm.trans (hm₀ x v w)
  have a49 := gC.dLZ gV e
    (fun x v w => (d7 x v w).symm)
  refine ⟨e, hincl, e.surjective.connectedSpace e.continuous, ?_,
    d7, a49, ?_, ?_, ?_⟩
  · intro hcompact
    let : CompactSpace C := isCompact_iff_compactSpace.mp hcompact
    exact e.toHomeomorph.compactSpace
  · exact gC.eG6 gV e.toEquiv a49
  · intro x
    exact gC.abj.av9 gV.abj
      isOpen_univ e.contMDiff.contMDiffOn (fun x _ v w => (d7 x v w).symm) (mem_univ x)
  · intro F
    exact gC.gkz gV e.toEquiv a49 F
end
section
open Set Function TopologicalSpace MeasureTheory
open Poincare.Geometry.Manifold.aEk Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Topology
namespace Poincare.Geometry.Manifold.aEk
private theorem sv3
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] {k : ℕ}
    (F : M → Fin (k + 1) → ℝ)
    (hF : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Fin (k + 1) → ℝ) ∞ F) (x : M)
    (hs : Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin (k + 1) → ℝ)
      (fun y => Fin.cons (α := fun _ : Fin (k + 1) => ℝ)
        (F y (Fin.last k)) (fun i => F y i.castSucc)) x)) :
    Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin (k + 1) → ℝ) F x) := by
  intro b
  obtain ⟨v, hv⟩ := hs (Fin.cons (b (Fin.last k)) (fun i => b i.castSucc))
  refine ⟨v, ?_⟩
  have aae := contMDiff_pi_space.mp hF
  have hj : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Fin (k + 1) → ℝ) ∞
      (fun y => Fin.cons (α := fun _ : Fin (k + 1) => ℝ)
        (F y (Fin.last k)) (fun i => F y i.castSucc)) :=
    contMDiff_pi_space.mpr (Fin.cases (aae (Fin.last k)) (fun i => aae i.castSucc))
  apply funext
  intro i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · have h := congrFun hv 0
    simpa only [dwU _ (contMDiff_pi_space.mp hj), Fin.cons_zero,
      dwU _ aae] using h
  · have h := congrFun hv i.succ
    simpa only [dwU _ (contMDiff_pi_space.mp hj), Fin.cons_succ,
      dwU _ aae] using h
private theorem sv4 {k : ℕ} (x c : Fin (k + 1) → ℝ) :
    Fin.cons (α := fun _ : Fin (k + 1) => ℝ) (x (Fin.last k)) (fun i => x i.castSucc) =
      Fin.cons (α := fun _ : Fin (k + 1) => ℝ) (c (Fin.last k)) (fun i => c i.castSucc) ↔ x = c := by
  constructor
  · intro h
    ext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · exact congrFun h 0
    · exact congrFun h i.succ
  · rintro rfl
    rfl
end Poincare.Geometry.Manifold.aEk
namespace PoincareMT.RiemannianMetric
private theorem sv5
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {m k : ℕ} [Fact (Module.finrank ℝ E = m + k)]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (TangentSpace 𝓘(ℝ, E)))
    {f h : M → Fin k → ℝ}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Fin k → ℝ) ∞ f)
    (hh : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Fin k → ℝ) ∞ h)
    (U : Opens M)
    (a47 : ∀ x ∈ U, Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin k → ℝ) f x))
    (a1f : ∀ x ∈ U, Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin k → ℝ) h x))
    {c d : Fin k → ℝ}
    (he : ∀ x, (x ∈ U ∧ f x = c) ↔ (x ∈ U ∧ h x = d)) :
    letI := ajb (m := m) hf U a47 c
    letI := ajb (m := m) hh U a1f d
    letI := akU (m := m) hf U a47 c
    letI := akU (m := m) hh U a1f d
    let gF := Induced.aOU g (abe f U c)
      (aF1 (m := m) hf U a47 c)
      (bRL (m := m) hf U a47 c)
    let gH := Induced.aOU g (abe h U d)
      (aF1 (m := m) hh U a1f d)
      (bRL (m := m) hh U a1f d)
    let e := eG4 (m := m) hf hh a47 a1f he
    ∀ x v w, gF.inner x v w = gH.inner (e x)
      (mfderiv (𝓡 m) (𝓡 m) e x v) (mfderiv (𝓡 m) (𝓡 m) e x w) := by
  let := ajb (m := m) hf U a47 c
  let := ajb (m := m) hh U a1f d
  let := akU (m := m) hf U a47 c
  let := akU (m := m) hh U a1f d
  let e := eG4 (m := m) hf hh a47 a1f he
  dsimp only
  intro x v w
  have hcomp := mfderiv_comp x
    ((aF1 hh U a1f d (e x)).mdifferentiableAt (by simp))
    (e.contMDiff.mdifferentiable (by simp) x)
  have heq : abe h U d ∘ e = abe f U c := rfl
  rw [heq] at hcomp
  change g.inner (abe f U c x)
      (mfderiv (𝓡 m) 𝓘(ℝ, E) (abe f U c) x v)
      (mfderiv (𝓡 m) 𝓘(ℝ, E) (abe f U c) x w) =
    g.inner (abe h U d (e x))
      (mfderiv (𝓡 m) 𝓘(ℝ, E) (abe h U d) (e x)
        (mfderiv (𝓡 m) (𝓡 m) e x v))
      (mfderiv (𝓡 m) 𝓘(ℝ, E) (abe h U d) (e x)
        (mfderiv (𝓡 m) (𝓡 m) e x w))
  rw [hcomp]
  rfl
end PoincareMT.RiemannianMetric
theorem PoincareMT.RiemannianMetric.nN1
    {d k : ℕ} {M : Type*} [TopologicalSpace M] [T3Space M]
    [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin ((d + 1) + k))) M]
    [IsManifold (𝓡 ((d + 1) + k)) ∞ M]
    (g : PoincareMT.RiemannianMetric ((d + 1) + k) M)
    (f : Fin (k + 1) → M → ℝ)
    (hf : ∀ i, ContMDiff (𝓡 ((d + 1) + k)) 𝓘(ℝ, ℝ) ∞ (f i))
    (U : TopologicalSpace.Opens M)
    (hprefix : ∀ x ∈ U, Function.Surjective
      (mfderiv (𝓡 ((d + 1) + k)) 𝓘(ℝ, Fin k → ℝ)
        (fun y (i : Fin k) => f i.castSucc y) x)) :
    let P := fun y (i : Fin k) => f i.castSucc y
    let hP : ContMDiff (𝓡 ((d + 1) + k)) 𝓘(ℝ, Fin k → ℝ) ∞ P :=
      contMDiff_pi_space.mpr (fun i => hf i.castSucc)
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin ((d + 1) + k))) =
      (d + 1) + k) := ⟨finrank_euclideanSpace_fin⟩
    letI (c : Fin k → ℝ) := ajb (m := d + 1) hP U hprefix c
    letI (c : Fin k → ℝ) := akU (m := d + 1) hP U hprefix c
    (∀ c : Fin k → ℝ, ∀ x : afj P U c,
      mfderiv (𝓡 (d + 1)) 𝓘(ℝ, ℝ)
        (f (Fin.last k) ∘ abe P U c) x ≠ 0) →
    let F := fun y i => f i y
    let hF : ContMDiff (𝓡 ((d + 1) + k)) 𝓘(ℝ, Fin (k + 1) → ℝ) ∞ F :=
      contMDiff_pi_space.mpr hf
    ∃ kL : ∀ x ∈ U, Function.Surjective
        (mfderiv (𝓡 ((d + 1) + k)) 𝓘(ℝ, Fin (k + 1) → ℝ) F x),
      ∀ c : Fin (k + 1) → ℝ,
        let cP := fun i : Fin k => c i.castSucc
        let gP := g.aoz hP U hprefix cP
        let φP := f (Fin.last k) ∘ abe P U cP
        let hφP := (hf (Fin.last k)).comp
          (aF1 (m := d + 1) hP U hprefix cP)
        ∃ oW : ∀ x : afj P U cP,
            mfderiv (𝓡 (d + 1)) 𝓘(ℝ, ℝ) φP x ≠ 0,
          letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin ((d + 1) + k))) =
            d + (k + 1)) := ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
          letI := ajb (m := d) hF U kL c
          letI := akU (m := d) hF U kL c
          let c7l := PoincareMT.RiemannianMetric.Induced.aOU g
            (abe F U c)
            (aF1 (m := d) hF U kL c)
            (bRL (m := d) hF U kL c)
          ∀ A : Set M,
            (gP.awL hφP ⊤ (fun x _ => oW x) (c (Fin.last k))).real
              {z | abe P U cP (aai φP ⊤ (c (Fin.last k)) z) ∈ A} =
            (PoincareMT.RiemannianMetric.e6 c7l).real
              {y | abe F U c y ∈ A} := by
  classical
  let P := fun y (i : Fin k) => f i.castSucc y
  let hP : ContMDiff (𝓡 ((d + 1) + k)) 𝓘(ℝ, Fin k → ℝ) ∞ P :=
    contMDiff_pi_space.mpr (fun i => hf i.castSucc)
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin ((d + 1) + k))) =
    (d + 1) + k) := ⟨finrank_euclideanSpace_fin⟩
  let (c : Fin k → ℝ) := ajb (m := d + 1) hP U hprefix c
  let (c : Fin k → ℝ) := akU (m := d + 1) hP U hprefix c
  dsimp only
  intro hlast
  let F := fun y i => f i y
  have hF : ContMDiff (𝓡 ((d + 1) + k)) 𝓘(ℝ, Fin (k + 1) → ℝ) ∞ F :=
    contMDiff_pi_space.mpr hf
  let joint := fun y => Fin.cons (α := fun _ : Fin (k + 1) => ℝ)
    (f (Fin.last k) y) (P y)
  obtain ⟨aox, a3K, hiter⟩ :=
    g.sq5 hP (hf (Fin.last k))
      U hprefix hlast
  have kL : ∀ x ∈ U, Surjective
      (mfderiv (𝓡 ((d + 1) + k)) 𝓘(ℝ, Fin (k + 1) → ℝ) F x) := by
    intro x hx
    exact sv3 F hF x (aox x hx)
  refine ⟨kL, ?_⟩
  intro c
  let cP := fun i : Fin k => c i.castSucc
  let t := c (Fin.last k)
  let gP := g.aoz hP U hprefix cP
  let φP := f (Fin.last k) ∘ abe P U cP
  let hφP := (hf (Fin.last k)).comp
    (aF1 (m := d + 1) hP U hprefix cP)
  obtain ⟨oW, z4⟩ := hiter cP t
  refine ⟨oW, ?_⟩
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let := ahu hφP ⊤ (fun x _ => oW x) d t
  let := alx hφP ⊤ (fun x _ => oW x) d t
  let cea := PoincareMT.RiemannianMetric.arI
    hφP ⊤ (fun x _ => oW x) t gP
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin ((d + 1) + k))) =
    d + (k + 1)) := ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  let := ajb (m := d) a3K U aox (Fin.cons t cP)
  let := akU (m := d) a3K U aox (Fin.cons t cP)
  let b4i := PoincareMT.RiemannianMetric.Induced.aOU g
    (abe joint U (Fin.cons t cP))
    (aF1 (m := d) a3K U aox (Fin.cons t cP))
    (bRL (m := d) a3K U aox (Fin.cons t cP))
  let := ajb (m := d) hF U kL c
  let := akU (m := d) hF U kL c
  let c7l := PoincareMT.RiemannianMetric.Induced.aOU g
    (abe F U c) (aF1 (m := d) hF U kL c)
    (bRL (m := d) hF U kL c)
  obtain ⟨e₁, he₁, _, _, je1, _⟩ := z4
  have heq : ∀ x, (x ∈ U ∧ joint x = Fin.cons t cP) ↔ (x ∈ U ∧ F x = c) := by
    intro x
    exact and_congr_right (fun _ => sv4 (F x) c)
  let e₂ := eG4 (m := d) a3K hF aox kL heq
  have d7 := PoincareMT.RiemannianMetric.sv5
    (m := d) g a3K hF U aox kL heq
  have hdist : ∀ x y, PoincareMT.RiemannianMetric.edist c7l (e₂ x) (e₂ y) =
      PoincareMT.RiemannianMetric.edist b4i x y :=
    PoincareMT.RiemannianMetric.dLZ b4i c7l e₂ d7
  have je2 := PoincareMT.RiemannianMetric.eG6
    b4i c7l e₂.toEquiv hdist
  have aEL (x : akZ φP ⊤ t) :
      abe F U c (e₂ (e₁ x)) =
        abe P U cP (aai φP ⊤ t x) := by
    change abe joint U (Fin.cons t cP) (e₁.toEquiv x) = _
    rw [he₁]
    rfl
  intro A
  have hvol := (je2.comp je1).measure_preimage_emb
    (e₁.trans e₂).toHomeomorph.measurableEmbedding (abe F U c ⁻¹' A)
  have hpre : (e₂.toEquiv ∘ e₁) ⁻¹' (abe F U c ⁻¹' A) =
      {z | abe P U cP (aai φP ⊤ t z) ∈ A} := by
    ext x
    change abe F U c (e₂ (e₁ x)) ∈ A ↔ _
    rw [aEL]
    rfl
  rw [hpre] at hvol
  exact congrArg ENNReal.toReal hvol
end
section
open Set Function TopologicalSpace MeasureTheory
open Poincare.Geometry.Manifold.aEk Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Topology
set_option maxHeartbeats 800000
theorem PoincareMT.RiemannianMetric.srJ
    {m k : ℕ} {M : Type*} [TopologicalSpace M] [T3Space M]
    [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin ((m + 1) + k))) M]
    [IsManifold (𝓡 ((m + 1) + k)) ∞ M]
    (g : PoincareMT.RiemannianMetric ((m + 1) + k) M)
    {f : M → Fin k → ℝ} {F : M → ℝ}
    (hf : ContMDiff (𝓡 ((m + 1) + k)) 𝓘(ℝ, Fin k → ℝ) ∞ f)
    (hF : ContMDiff (𝓡 ((m + 1) + k)) 𝓘(ℝ, ℝ) ∞ F)
    (U : Opens M)
    (hreg : ∀ x ∈ U, Function.Surjective
      (mfderiv (𝓡 ((m + 1) + k)) 𝓘(ℝ, Fin k → ℝ) f x)) :
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin ((m + 1) + k))) =
      (m + 1) + k) := ⟨finrank_euclideanSpace_fin⟩
    letI (c : Fin k → ℝ) := ajb (m := m + 1) hf U hreg c
    letI (c : Fin k → ℝ) := akU (m := m + 1) hf U hreg c
    (∀ c : Fin k → ℝ, ∀ x : afj f U c,
      mfderiv (𝓡 (m + 1)) 𝓘(ℝ, ℝ) (F ∘ abe f U c) x ≠ 0) →
    let joint := fun y => Fin.cons (α := fun _ : Fin (k + 1) => ℝ) (F y) (f y)
    ∃ aox : ∀ x ∈ U, Function.Surjective
        (mfderiv (𝓡 ((m + 1) + k)) 𝓘(ℝ, Fin (k + 1) → ℝ) joint x),
      ∃ a3K : ContMDiff (𝓡 ((m + 1) + k)) 𝓘(ℝ, Fin (k + 1) → ℝ) ∞ joint,
      ∀ (c : Fin k → ℝ) (b t : ℝ),
        let a9L := PoincareMT.RiemannianMetric.aoz hf U hreg c g
        let ψ := fun x : afj f U c => F (abe f U c x) - b
        let hψ : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ ψ :=
          (hF.comp (aF1 (m := m + 1) hf U hreg c)).sub contMDiff_const
        let W := a9L.ahS hψ
        let eG9 := a9L.atu hψ
        letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) :=
          ⟨finrank_euclideanSpace_fin⟩
        letI := ahu hψ W eG9 m t
        letI := alx hψ W eG9 m t
        let gkF := PoincareMT.RiemannianMetric.arI hψ W eG9 t a9L
        letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin ((m + 1) + k))) =
          m + (k + 1)) := ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
        letI := ajb (m := m) a3K U aox (Fin.cons (t + b) c)
        letI := akU (m := m) a3K U aox (Fin.cons (t + b) c)
        let b4i := PoincareMT.RiemannianMetric.Induced.aOU g
          (abe joint U (Fin.cons (t + b) c))
          (aF1 (m := m) a3K U aox (Fin.cons (t + b) c))
          (bRL (m := m) a3K U aox (Fin.cons (t + b) c))
        ∃ e : akZ ψ W t ≃ₘ⟮𝓡 m, 𝓡 m⟯ afj joint U (Fin.cons (t + b) c),
          (∀ x, abe joint U (Fin.cons (t + b) c) (e x) =
            abe f U c (aai ψ W t x)) ∧
          (∀ (x : akZ ψ W t) (v w : TangentSpace (𝓡 m) x),
            gkF.inner x v w = b4i.inner (e x)
              (mfderiv (𝓡 m) (𝓡 m) e x v) (mfderiv (𝓡 m) (𝓡 m) e x w)) ∧
          ∀ p : akZ ψ W t,
            let E := Poincare.eG5 e p
            let gC := gkF.aFF p
            let hC := PoincareMT.RiemannianMetric.aFF b4i (e p)
            (∀ x y, hC.edist (E x) (E y) = gC.edist x y) ∧
            MeasurePreserving E gC.e6 hC.e6 ∧
            (∀ x, gC.abj.aF x =
              hC.abj.aF (E x)) ∧
            (∀ K : Poincare.atD
                (EuclideanSpace ℝ (Fin m)) p → ℝ,
              (∫ x, K x ∂gC.e6) =
                ∫ y, K (E.symm y) ∂hC.e6) ∧
            ∀ Ψ : ℝ → ℝ,
              (∫ x, Ψ (gC.abj.aF x) ∂gC.e6) =
                ∫ y, Ψ (hC.abj.aF y) ∂hC.e6 := by
  classical
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin ((m + 1) + k))) =
    (m + 1) + k) := ⟨finrank_euclideanSpace_fin⟩
  let (c : Fin k → ℝ) := ajb (m := m + 1) hf U hreg c
  let (c : Fin k → ℝ) := akU (m := m + 1) hf U hreg c
  intro jes
  let joint := fun y => Fin.cons (α := fun _ : Fin (k + 1) => ℝ) (F y) (f y)
  obtain ⟨aox, a3K, hiter⟩ :=
    g.kGq hf hF U hreg jes
  refine ⟨aox, a3K, ?_⟩
  intro c b t
  let a9L := PoincareMT.RiemannianMetric.aoz hf U hreg c g
  let b4h := F ∘ abe f U c
  let bVC := hF.comp (aF1 (m := m + 1) hf U hreg c)
  let ψ := fun x : afj f U c => F (abe f U c x) - b
  let hψ : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ ψ := bVC.sub contMDiff_const
  let W := a9L.ahS hψ
  let eG9 := a9L.atu hψ
  have srK (x : afj f U c) :
      mfderiv (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ψ x ≠ 0 := by
    have hd : mfderiv (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ψ x =
        mfderiv (𝓡 (m + 1)) 𝓘(ℝ, ℝ) b4h x := by
      change mfderiv (𝓡 (m + 1)) 𝓘(ℝ, ℝ) (b4h - fun _ => b) x = _
      rw [mfderiv_sub (bVC.mdifferentiable (by simp) x) mdifferentiableAt_const,
        mfderiv_const, sub_zero]
    rw [hd]
    exact jes c x
  obtain ⟨oW, z4⟩ := hiter c (t + b)
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let := ahu hψ W eG9 m t
  let := alx hψ W eG9 m t
  let := ahu bVC ⊤ (fun x _ => oW x) m (t + b)
  let := alx bVC ⊤ (fun x _ => oW x) m (t + b)
  let gkF := PoincareMT.RiemannianMetric.arI hψ W eG9 t a9L
  let cea := PoincareMT.RiemannianMetric.arI bVC ⊤
    (fun x _ => oW x) (t + b) a9L
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin ((m + 1) + k))) =
    m + (k + 1)) := ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  let := ajb (m := m) a3K U aox (Fin.cons (t + b) c)
  let := akU (m := m) a3K U aox (Fin.cons (t + b) c)
  let b4i : PoincareMT.RiemannianMetric m (afj joint U (Fin.cons (t + b) c)) :=
    PoincareMT.RiemannianMetric.Induced.aOU g
      (abe joint U (Fin.cons (t + b) c))
      (aF1 (m := m) a3K U aox (Fin.cons (t + b) c))
      (bRL (m := m) a3K U aox (Fin.cons (t + b) c))
  obtain ⟨e₁, he₁, hm₁, hd₁⟩ := z4
  have heq (x : afj f U c) :
      (x ∈ W ∧ ψ x = t) ↔ (x ∈ (⊤ : Opens (afj f U c)) ∧ b4h x = t + b) := by
    have hxW : x ∈ W := (a9L.cx4 hψ x).mpr (srK x)
    simp only [hxW, Opens.mem_top, true_and]
    change F (abe f U c x) - b = t ↔
      F (abe f U c x) = t + b
    exact sub_eq_iff_eq_add
  let e₀ := g5U hψ bVC m eG9 (fun x _ => oW x) heq
  let e := e₀.trans e₁
  have hm₀ (x : akZ ψ W t) (v w : TangentSpace (𝓡 m) x) :
      gkF.inner x v w = cea.inner (e₀ x)
        (mfderiv (𝓡 m) (𝓡 m) e₀ x v) (mfderiv (𝓡 m) (𝓡 m) e₀ x w) :=
    a9L.kGx hψ bVC eG9
      (fun x _ => oW x) heq x v w
  have hm (x : akZ ψ W t) (v w : TangentSpace (𝓡 m) x) :
      gkF.inner x v w = b4i.inner (e x)
        (mfderiv (𝓡 m) (𝓡 m) e x v) (mfderiv (𝓡 m) (𝓡 m) e x w) := by
    rw [hm₀, hm₁]
    have hd := mfderiv_comp x (e₁.contMDiff.mdifferentiable (by simp) (e₀ x))
      (e₀.contMDiff.mdifferentiable (by simp) x)
    change mfderiv (𝓡 m) (𝓡 m) e x = _ at hd
    rw [hd]
    rfl
  refine ⟨e, ?_, hm, ?_⟩
  · intro x
    change abe joint U (Fin.cons (t + b) c) (e₁ (e₀ x)) = _
    have hval := congrArg (fun e : akZ b4h ⊤ (t + b) ≃
      afj joint U (Fin.cons (t + b) c) =>
        abe joint U (Fin.cons (t + b) c) (e (e₀ x))) he₁
    exact hval
  · intro p
    have ad5 := gkF.nMJ b4i e hm p
    exact ⟨ad5.2.1, ad5.2.2.1, ad5.2.2.2.1,
      ad5.2.2.2.2.1, ad5.2.2.2.2.2⟩
end
section
open Set MeasureTheory Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
omit [IsManifold (𝓡 n) ∞ M] in
private lemma kGo {φ q : M → ℝ}
    (hφ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ)
    (hq : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ q)
    (hreg : ∀ x ∈ tsupport φ, q x ≠ 0) :
    ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => φ x / q x) := by
  intro x
  by_cases hx : x ∈ tsupport φ
  · simpa only [div_eq_mul_inv, Pi.mul_def] using (hφ x).mul ((hq x).inv₀ (hreg x hx))
  · apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    simp [hy]
private lemma nMv (D : aO g)
    {φ q : M → ℝ} (hφ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ)
    (hq : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ q)
    (hreg : ∀ x ∈ tsupport φ, q x ≠ 0)
    (x : M) (v : TangentSpace (𝓡 n) x) :
    g.inner x (D.gradient (fun y => φ y / q y) x) v =
      g.inner x (D.gradient φ x) v / q x -
        φ x / (q x) ^ 2 * g.inner x (D.gradient q x) v := by
  have hw := kGo hφ hq hreg
  have heq : (fun y => q y * (φ y / q y)) = φ := by
    funext y
    by_cases hy : y ∈ tsupport φ
    · field_simp [hreg y hy]
    · simp [image_eq_zero_of_notMem_tsupport hy]
  by_cases hx : x ∈ tsupport φ
  · have h := D.biq ((hq x).mdifferentiableAt (by simp))
      ((hw x).mdifferentiableAt (by simp))
    rw [heq] at h
    have hi := congrArg (fun z => g.inner x z v) h
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul] at hi
    have hqx := hreg x hx
    field_simp
    field_simp at hi
    nlinarith only [hi]
  · have hsupport : tsupport (fun y => φ y / q y) ⊆ tsupport φ := by
      apply closure_mono
      simp only [Function.support_div]
      exact inter_subset_left
    rw [D.bVB (fun hy => hx (hsupport hy)),
      D.bVB hx, image_eq_zero_of_notMem_tsupport hx]
    simp
variable [MeasurableSpace M] [BorelSpace M] [T3Space M]
theorem sqP (D : aO g)
    {φ f : M → ℝ} (hφ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ)
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hφc : HasCompactSupport φ)
    (hreg : ∀ x ∈ tsupport φ, g.inner x (D.gradient f x) (D.gradient f x) ≠ 0) :
    let q := fun x => g.inner x (D.gradient f x) (D.gradient f x)
    (∫ x, φ x * (((D.laplacian f x) ^ 2 -
        (∑ i, ∑ j, (D.k8 f x
          (g.orthonormalBasis x i) (g.orthonormalBasis x j)) ^ 2)) / q x -
      D.laplacian f x * g.inner x (D.gradient q x) (D.gradient f x) / (q x) ^ 2 +
      g.inner x (D.gradient q x) (D.gradient q x) / (2 * (q x) ^ 2) -
      D.e4 x (D.gradient f x) (D.gradient f x) / q x) ∂g.e6) =
    ∫ x, g.inner x (D.gradient φ x) (D.gradient q x) / (2 * q x) -
      D.laplacian f x * g.inner x (D.gradient φ x) (D.gradient f x) / q x
      ∂g.e6 := by
  dsimp only
  let q := fun x => g.inner x (D.gradient f x) (D.gradient f x)
  let w := fun x => φ x / q x
  let A := fun x => w x * ((D.laplacian f x) ^ 2 -
    (∑ i, ∑ j, (D.k8 f x
      (g.orthonormalBasis x i) (g.orthonormalBasis x j)) ^ 2) -
    D.e4 x (D.gradient f x) (D.gradient f x))
  let B := fun x => (1 / 2 : ℝ) * g.inner x (D.gradient w x) (D.gradient q x) -
    D.laplacian f x * g.inner x (D.gradient w x) (D.gradient f x)
  let C := fun x => (φ x / (q x) ^ 2) *
    (D.laplacian f x * g.inner x (D.gradient q x) (D.gradient f x) -
      (1 / 2 : ℝ) * g.inner x (D.gradient q x) (D.gradient q x))
  have hq : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ q := D.bBL hf hf
  have hw : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ w := kGo hφ hq hreg
  have hwc : HasCompactSupport w := by
    apply HasCompactSupport.of_support_subset_isCompact hφc
    intro x hx
    by_contra hx'
    exact hx (by simp [w, image_eq_zero_of_notMem_tsupport hx'])
  have hA : Integrable A g.e6 := D.sqQ hw hf hwc
  have hB : Integrable B g.e6 :=
    ((D.c66 hw hq hwc).const_mul _).sub
      (((D.bir hf).mul (D.bsj hw hf)).integrable_of_hasCompactSupport
          (D.cXZ hwc f).mul_left)
  have hw₂ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => φ x / (q x) ^ 2) :=
    kGo hφ (hq.pow 2) (fun x hx => pow_ne_zero _ (hreg x hx))
  have hC : Integrable C g.e6 := by
    apply (hw₂.continuous.mul
      (((D.bir hf).mul (D.bsj hq hf)).sub
        ((D.bsj hq hq).const_mul (1 / 2 : ℝ)))).integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact hφc
    intro x hx
    by_contra hx'
    exact hx (by simp [image_eq_zero_of_notMem_tsupport hx'])
  have hi : (∫ x, A x ∂g.e6) = ∫ x, B x ∂g.e6 :=
    D.sqR hw hf hwc
  calc
    _ = ∫ x, A x - C x ∂g.e6 := by
      apply integral_congr_ae
      filter_upwards [] with x
      dsimp only [A, C, w]
      dsimp only [q] at *
      by_cases hx : q x = 0
      · dsimp only [q] at hx
        simp [hx]
      · dsimp only [q] at hx
        field_simp
        ring
    _ = (∫ x, A x ∂g.e6) - ∫ x, C x ∂g.e6 := integral_sub hA hC
    _ = ∫ x, B x - C x ∂g.e6 := by rw [hi, integral_sub hB hC]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with x
      dsimp only [B, C, w]
      rw [nMv D hφ hq hreg,
        nMv D hφ hq hreg]
      dsimp only [q]
      by_cases hx : q x = 0
      · dsimp only [q] at hx
        simp [hx]
      · dsimp only [q] at hx
        field_simp
        ring
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.RiemannianMetric
theorem kGy
    {n : ℕ} {M : Type*} [TopologicalSpace M] [T3Space M]
    [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (D : aO g)
    (hcomplete : mC g)
    (hsec : ∀ x (v w : TangentSpace (𝓡 n) x), -1 ≤ D.oH x v w)
    (C : ℝ)
    (hbound : ∀ (N : Type) [TopologicalSpace N] [T3Space N]
      [MeasurableSpace N] [BorelSpace N]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
      [PreconnectedSpace N] (h : RiemannianMetric n N) (E : aO h),
      mC h →
      (∀ x (v w : TangentSpace (𝓡 n) x), -1 ≤ E.oH x v w) →
      ∀ q, (∫ x in h.ball q 1, E.aF x ∂h.e6) ≤ C)
    (p : M) :
    (∫ x in g.ball p 1, D.aF x ∂g.e6) ≤ C := by
  apply g.srN D hcomplete hsec C ?_ p
  intro N _ _ _ _ _ _ _ h E jeu kGz q
  let : SecondCountableTopology N := h.secondCountableTopology
  let : Small.{0} N := Poincare.Topology.SecondCountable.small N
  let : ChartedSpace (EuclideanSpace ℝ (Fin n)) (Shrink.{0} N) :=
    Poincare.Manifold.emu _ N
  let : IsManifold (𝓡 n) ∞ (Shrink.{0} N) :=
    Poincare.Manifold.gkr (𝓡 n) N
  let : T3Space (Shrink.{0} N) :=
    (Poincare.Topology.SecondCountable.bBI N).t3Space
  let : MeasurableSpace (Shrink.{0} N) := borel (Shrink.{0} N)
  let : BorelSpace (Shrink.{0} N) := ⟨rfl⟩
  let : PreconnectedSpace (Shrink.{0} N) := srO
  have hb := hbound (Shrink.{0} N) h.shrink h.shrink.abj
    (h.e8C.mpr jeu)
    (h.srP E kGz) ((equivShrink N) q)
  simpa only [h.srQ E, Equiv.symm_apply_apply] using hb
end PoincareMT.RiemannianMetric
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff Manifold
open PoincareMT.Topology.Surface
namespace PoincareMT
theorem h9o
    {I : Type*} [Finite I] [Nonempty I]
    (face : I → auq d6)
    (C : I → OpenPartialHomeomorph d6 d6)
    (b : I → AffineBasis (Fin 3) ℝ d6)
    (hsource : ∀ i, convexHull ℝ (range (b i)) ⊆ (C i).source)
    (o7 : ∀ i, (face i).carrier = C i '' convexHull ℝ (range (b i)))
    (fq : ∀ i k, ((face i).boundary k).map = C i ∘
      adz (b i (k.succAbove 0)) (b i (k.succAbove 1)))
    (cW : ∀ i j, i ≠ j →
      (face i).carrier ∩ (face j).carrier ⊆ frontier (face i).carrier)
    (hinter : ∀ i j, i ≠ j →
      (∃ k l : Fin 3, (face i).carrier ∩ (face j).carrier =
          ((face i).boundary k).map '' Icc (0 : ℝ) 1 ∧
        ((face i).boundary k).map '' Icc (0 : ℝ) 1 =
          ((face j).boundary l).map '' Icc (0 : ℝ) 1) ∨
      ∃ v : Fin 3, (face i).carrier ∩ (face j).carrier ⊆ {C i (b i v)})
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hdisj : Disjoint U V) (afW : frontier U = frontier V)
    (hclosure : closure U ∪ closure V = univ)
    (wD : (⋃ i, (face i).carrier) = closure U) (aNL : IsPreconnected V) :
    (1 : ℤ) ≤ (Nat.card (Euler.ali C b) : ℤ) -
      Nat.card (aSA face) + Nat.card I := by
  classical
  let _ := Fintype.ofFinite I
  let _ := Fintype.ofFinite (Euler.ali C b)
  let _ := Fintype.ofFinite (aSA face)
  let _ : Nonempty (Euler.ali C b) :=
    ⟨Euler.crz C b (Classical.arbitrary I) 0⟩
  let ends := Euler.bx8 face C b
  let edge := fun e : aSA face => (btd face e).map
  have oGa (i : I) (k : Fin 3) :
      InjOn ((face i).boundary k).map (Icc (0 : ℝ) 1) := by
    have hne : b i (k.succAbove 1) - b i (k.succAbove 0) ≠ 0 := by
      apply sub_ne_zero.mpr
      intro heq
      have h := Fin.succAbove_right_injective (p := k) ((b i).ind.injective heq)
      norm_num at h
    have acW {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
        adz (b i (k.succAbove 0)) (b i (k.succAbove 1)) t ∈ (C i).source :=
      hsource i (Euler.fe1 (b i) k
        (Euler.b9v _ _ ▸ mem_image_of_mem _ ht))
    intro t ht s hs heq
    rw [fq] at heq
    exact smul_left_injective ℝ hne (add_left_cancel ((C i).injOn (acW ht) (acW hs) heq))
  have hcont (e : aSA face) : ContinuousOn (edge e) (Icc 0 1) :=
    (btd face e).smooth.continuousOn
  have hinj (e : aSA face) : InjOn (edge e) (Icc 0 1) :=
    oGa e.out.1 e.out.2
  have hstart (e : aSA face) :
      edge e 0 = ((ends e).1 : d6) := by
    dsimp only [edge, ends, Euler.bx8, Euler.crz, btd]
    rw [fq]
    simp [adz]
  have j6 (e : aSA face) :
      edge e 1 = ((ends e).2 : d6) := by
    dsimp only [edge, ends, Euler.bx8, Euler.crz, btd]
    rw [fq]
    simp [adz]
  have nZ (e d : aSA face) (hed : e ≠ d) :
      edge e '' Icc 0 1 ∩ edge d '' Icc 0 1 ⊆ {edge e 0, edge e 1} := by
    apply Euler.iaj face C b hsource fq oGa hinter
      e.out.1 d.out.1 e.out.2 d.out.2
    intro heq
    apply hed
    have h := (dkW face e.out.1 d.out.1 e.out.2 d.out.2).mpr heq
    exact (Quotient.out_eq e).symm.trans (h.trans (Quotient.out_eq d))
  obtain ⟨hclosed, l7, _, hcover, _⟩ :=
    oGb face C b hsource o7 cW hU hV hdisj
      afW hclosure wD
  obtain ⟨adjacent, _, hinc⟩ := uJM
    face C b hsource o7 fq cW hinter hU hV hdisj afW hclosure wD
  have oGc := uJN face C b hsource o7 cW
    hU hV hdisj afW wD aNL
  have aAc := uJw ends
    (fun v : Euler.ali C b => (v : d6)) Subtype.val_injective
    edge hcont hinj hstart j6 nZ (dmZ face V)
    hclosed l7 (fun a => (oGc a).1) hcover (fun a => (oGc a).2) adjacent hinc
  simpa only [Nat.card_eq_fintype_card] using
    uJO ends adjacent aAc
end PoincareMT
end
end
section
noncomputable section
open Set Metric MeasureTheory
open scoped Topology ContDiff
namespace PoincareMT.amO
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem jsc
    {q : ℂ → E} {H : E → F} {K U : Set ℂ} {V : Set E}
    (hK : IsCompact K) (hU : IsOpen U) (hV : IsOpen V)
    (hq : ContinuousOn q K) (hq1 : ContDiffOn ℝ 1 q U)
    (hqV : MapsTo q K V) (hH : ContDiffOn ℝ 1 H V)
    (v : ℂ) (hdq : MemLp (fun z => fderiv ℝ q z v) 2 (volume.restrict (K ∩ U))) :
    MemLp (fun z => fderiv ℝ (H ∘ q) z v) 2 (volume.restrict (K ∩ U)) := by
  have hD : ContinuousOn (fderiv ℝ H) V := hH.continuousOn_fderiv_of_isOpen hV (by simp)
  have hDq : ContinuousOn (fun z => fderiv ℝ H (q z)) K := hD.comp hq hqV
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hDq
  have hKU : MeasurableSet (K ∩ U) := hK.measurableSet.inter hU.measurableSet
  have hm : AEStronglyMeasurable (fun z => fderiv ℝ H (q z))
      (volume.restrict (K ∩ U)) :=
    (hDq.mono inter_subset_left).aestronglyMeasurable hKU
  have hh : MemLp (fun z => fderiv ℝ H (q z) (fderiv ℝ q z v))
      2 (volume.restrict (K ∩ U)) := by
    apply hdq.of_le_mul (c := C)
    · exact (ContinuousLinearMap.id ℝ (E →L[ℝ] F)).aestronglyMeasurable_comp₂ hm hdq.1
    · filter_upwards [ae_restrict_mem hKU] with z hz
      exact ((fderiv ℝ H (q z)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hC z hz.1) (norm_nonneg _))
  apply hh.ae_eq
  filter_upwards [ae_restrict_mem hKU] with z hz
  have hdz := ((hH.contDiffAt (hV.mem_nhds (hqV hz.1))).differentiableAt
    one_ne_zero).hasFDerivAt.comp z
      ((hq1.contDiffAt (hU.mem_nhds hz.2)).differentiableAt one_ne_zero).hasFDerivAt
  exact (congrArg (fun L : ℂ →L[ℝ] F => L v) hdz.fderiv).symm
def b5k (G : E →L[ℝ] E →L[ℝ] ℝ) (a b : E) : E →L[ℝ] E :=
  (G a a)⁻¹ • ((G a).smulRight a + (G b).smulRight b)
theorem h4J (G : E →L[ℝ] E →L[ℝ] ℝ) (a b v : E) :
    b5k G a b v = (G a a)⁻¹ • (G a v • a + G b v • b) := rfl
theorem tSm (G : E →L[ℝ] E →L[ℝ] ℝ)
    (hG : ∀ v w, G v w = G w v) {a b : E}
    (hpos : G a a ≠ 0) (hab : G a b = 0) (hbb : G b b = G a a) :
    b5k G a b a = a ∧ b5k G a b b = b := by
  have hba : G b a = 0 := (hG b a).trans hab
  constructor
  · rw [h4J, hba, zero_smul, add_zero, smul_smul,
      inv_mul_cancel₀ hpos, one_smul]
  · rw [h4J, hab, zero_smul, zero_add, hbb, smul_smul,
      inv_mul_cancel₀ hpos, one_smul]
theorem tSI :
    ContDiffOn ℝ ∞
      (fun q : (E →L[ℝ] E →L[ℝ] ℝ) × (E × E) => b5k q.1 q.2.1 q.2.2)
      {q | q.1 q.2.1 q.2.1 ≠ 0} := by
  have ha : ContDiff ℝ ∞ (fun q : (E →L[ℝ] E →L[ℝ] ℝ) × (E × E) => q.2.1) :=
    contDiff_fst.comp contDiff_snd
  have hb : ContDiff ℝ ∞ (fun q : (E →L[ℝ] E →L[ℝ] ℝ) × (E × E) => q.2.2) :=
    contDiff_snd.comp contDiff_snd
  have hGa := contDiff_fst.clm_apply ha
  have hGb := contDiff_fst.clm_apply hb
  exact ((hGa.clm_apply ha).contDiffOn.inv (fun _ h => h)).smul
    ((hGa.smulRight ha).add (hGb.smulRight hb)).contDiffOn
theorem tSb (G : E →L[ℝ] E →L[ℝ] ℝ)
    (hG : ∀ v w, G v w = G w v) {a b : E}
    (hab : G a b = 0) (hbb : G b b = G a a)
    (c d : ℝ) (hcd : c ^ 2 + d ^ 2 ≠ 0) :
    b5k G (c • a + d • b) ((-d) • a + c • b) =
      b5k G a b := by
  have hba : G b a = 0 := (hG b a).trans hab
  have hden : G (c • a + d • b) (c • a + d • b) =
      (c ^ 2 + d ^ 2) * G a a := by
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hab, hba, hbb]
    ring
  apply ContinuousLinearMap.ext
  intro v
  have hnum : G (c • a + d • b) v • (c • a + d • b) +
      G ((-d) • a + c • b) v • ((-d) • a + c • b) =
      (c ^ 2 + d ^ 2) • (G a v • a + G b v • b) := by
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    module
  rw [h4J, hden, hnum, h4J, smul_smul,
    mul_inv_rev, mul_assoc, inv_mul_cancel₀ hcd, mul_one]
theorem tSJ
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {P : X → E →L[ℝ] E} {f : X → E} {z : X}
    (hP : DifferentiableAt ℝ P z) (hf : ContDiffAt ℝ 2 f z)
    (v w : X)
    (hfix : ∀ᶠ y in 𝓝 z, P y (fderiv ℝ f y w) = fderiv ℝ f y w) :
    fderiv ℝ (fderiv ℝ f) z v w - P z (fderiv ℝ (fderiv ℝ f) z v w) =
      fderiv ℝ P z v (fderiv ℝ f z w) := by
  have hDf : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (show (1 : ℕ∞ω) + 1 ≤ 2 by norm_num)).differentiableAt one_ne_zero
  have hcol := hDf.hasFDerivAt.clm_apply (hasFDerivAt_const w z)
  have hprod := hP.hasFDerivAt.clm_apply hcol
  have he : (fun y => P y (fderiv ℝ f y w)) =ᶠ[𝓝 z]
      (fun y => fderiv ℝ f y w) := hfix
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [hprod.fderiv, hcol.fderiv] at hd
  have hv := congrArg (fun L : X →L[ℝ] E => L v) hd
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, zero_apply, zero_add, map_zero] at hv
  exact (eq_sub_of_add_eq' hv).symm
theorem tSc
    {G : ℂ → E →L[ℝ] E →L[ℝ] ℝ} {a b : ℂ → E} {K U : Set ℂ}
    (hK : IsCompact K) (hU : IsOpen U)
    (hG : ContinuousOn G K) (ha : ContinuousOn a K) (hb : ContinuousOn b K)
    (hG1 : ContDiffOn ℝ 1 G U) (ha1 : ContDiffOn ℝ 1 a U)
    (hb1 : ContDiffOn ℝ 1 b U)
    (hne : ∀ z ∈ K, G z (a z) (a z) ≠ 0) (v : ℂ)
    (hDG : MemLp (fun z => fderiv ℝ G z v) 2 (volume.restrict (K ∩ U)))
    (hDa : MemLp (fun z => fderiv ℝ a z v) 2 (volume.restrict (K ∩ U)))
    (hDb : MemLp (fun z => fderiv ℝ b z v) 2 (volume.restrict (K ∩ U))) :
    MemLp (fun z => fderiv ℝ (fun w => b5k (G w) (a w) (b w)) z v)
      2 (volume.restrict (K ∩ U)) := by
  let : NormedAddCommGroup ((E →L[ℝ] E →L[ℝ] ℝ) × (E × E)) := inferInstance
  let : NormedSpace ℝ ((E →L[ℝ] E →L[ℝ] ℝ) × (E × E)) := inferInstance
  let q : ℂ → (E →L[ℝ] E →L[ℝ] ℝ) × (E × E) := fun z => (G z, a z, b z)
  let V : Set ((E →L[ℝ] E →L[ℝ] ℝ) × (E × E)) := {w | w.1 w.2.1 w.2.1 ≠ 0}
  have hV : IsOpen V := isOpen_ne_fun
    ((continuous_fst.clm_apply (continuous_fst.comp continuous_snd)).clm_apply
      (continuous_fst.comp continuous_snd)) continuous_const
  have hq : ContinuousOn q K := hG.prodMk (ha.prodMk hb)
  have hq1 : ContDiffOn ℝ 1 q U := hG1.prodMk (ha1.prodMk hb1)
  have hdq : MemLp (fun z => fderiv ℝ q z v) 2 (volume.restrict (K ∩ U)) := by
    have hh : MemLp (fun z => (fderiv ℝ G z v, fderiv ℝ a z v, fderiv ℝ b z v))
        2 (volume.restrict (K ∩ U)) :=
      memLp_prod_iff.mpr ⟨hDG, memLp_prod_iff.mpr ⟨hDa, hDb⟩⟩
    apply hh.ae_eq
    filter_upwards [ae_restrict_mem (hK.measurableSet.inter hU.measurableSet)] with z hz
    have hD := ((hG1.contDiffAt (hU.mem_nhds hz.2)).differentiableAt
      one_ne_zero).hasFDerivAt.prodMk
        (((ha1.contDiffAt (hU.mem_nhds hz.2)).differentiableAt one_ne_zero).hasFDerivAt.prodMk
          ((hb1.contDiffAt (hU.mem_nhds hz.2)).differentiableAt one_ne_zero).hasFDerivAt)
    exact (congrArg (fun L : ℂ →L[ℝ] ((E →L[ℝ] E →L[ℝ] ℝ) × (E × E)) => L v)
      hD.fderiv).symm
  have hqV : MapsTo q K V := fun z hz => hne z hz
  exact jsc hK hU hV hq hq1 hqV
    (tSI.of_le (by simp)) v hdq
end PoincareMT.amO
end
end
section
noncomputable section
open Set Filter Complex Metric
open scoped Topology ContDiff BigOperators
namespace PoincareMT.atB
open amO
theorem olt
    {g : RiemannianMetric 3 lQ} (D : aO g)
    {G : aW → lQ} {O : Set aW} (hO : IsOpen O)
    {p : ℂ} (hp : ‖p‖ = 1) (hpO : orthonormalBasisOneI.repr p ∈ O)
    (hG : ContDiffOn ℝ 1 G (n7 ∩ O))
    (hGi : ContDiffOn ℝ ∞ G (ball (0 : aW) 1 ∩ O))
    (heq : ∀ z ∈ ball (0 : aW) 1 ∩ O,
      (∑ i : Fin 2, fderiv ℝ (fderiv ℝ G) z
        (EuclideanSpace.basisFun (Fin 2) ℝ i) (EuclideanSpace.basisFun (Fin 2) ℝ i)) +
        ∑ i : Fin 2, ak2.ajw D (G z)
          (fderiv ℝ G z (EuclideanSpace.basisFun (Fin 2) ℝ i))
          (fderiv ℝ G z (EuclideanSpace.basisFun (Fin 2) ℝ i)) = 0)
    {V : Set lQ} (hV : IsOpen V) (hpV : G (orthonormalBasisOneI.repr p) ∈ V) :
    let P := orthonormalBasisOneI.repr ∘ awh p
    let H := G ∘ P
    ∃ r : ℝ, 0 < r ∧
      MapsTo P (closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}) (n7 ∩ O) ∧
      MapsTo P (ball (0 : ℂ) r ∩ {z | 0 < z.im}) (ball (0 : aW) 1 ∩ O) ∧
      MapsTo H (closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}) V ∧
      ContDiffOn ℝ 1 H (closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}) ∧
      ContDiffOn ℝ ∞ H (ball (0 : ℂ) r ∩ {z | 0 < z.im}) ∧
      ∀ z ∈ ball (0 : ℂ) r ∩ {w | 0 < w.im},
        ahO (amD H) z = bfp D H z (amD H z) := by
  let e := orthonormalBasisOneI.repr.toContinuousLinearEquiv
  let P := e ∘ awh p
  let H := G ∘ P
  have hpK : e p ∈ n7 ∩ O := by
    refine ⟨?_, hpO⟩
    rw [n7, mem_closedBall_zero_iff]
    change ‖orthonormalBasisOneI.repr p‖ ≤ 1
    rw [orthonormalBasisOneI.repr.norm_map, hp]
  have hP : ContDiff ℝ ∞ P := e.contDiff.comp
    ((gsI p).restrict_scalars ℝ)
  have hP0 : P 0 = e p := by simp [P, awh]
  have hcap : ∀ᶠ y in 𝓝[n7 ∩ O] (e p), G y ∈ V :=
    hG.continuousOn _ hpK (hV.mem_nhds hpV)
  obtain ⟨W, hW, dma⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hcap
  have hpre : ∀ᶠ z in 𝓝 (0 : ℂ), P z ∈ W ∩ O := by
    have hc : Tendsto P (𝓝 0) (𝓝 (e p)) := by
      simpa only [hP0] using hP.continuous.tendsto 0
    exact hc.eventually (inter_mem hW (hO.mem_nhds hpO))
  obtain ⟨eta, jh, tQR⟩ := Metric.mem_nhds_iff.mp hpre
  let r := eta / 2
  have hr : 0 < r := half_pos jh
  have hball (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) r) : P z ∈ W ∩ O :=
    tQR ((closedBall_subset_ball (by dsimp only [r]; linarith)) hz)
  have hclosed : MapsTo P (closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im})
      (n7 ∩ O) := by
    intro z hz
    refine ⟨?_, (hball z hz.1).2⟩
    rw [n7, mem_closedBall_zero_iff]
    change ‖orthonormalBasisOneI.repr (awh p z)‖ ≤ 1
    rw [orthonormalBasisOneI.repr.norm_map]
    exact (tQS hp z).mpr hz.2
  have hopen : MapsTo P (ball (0 : ℂ) r ∩ {z | 0 < z.im})
      (ball (0 : aW) 1 ∩ O) := by
    intro z hz
    refine ⟨?_, (hball z (ball_subset_closedBall hz.1)).2⟩
    rw [mem_ball_zero_iff]
    change ‖orthonormalBasisOneI.repr (awh p z)‖ < 1
    rw [orthonormalBasisOneI.repr.norm_map]
    exact (h4x hp z).mpr hz.2
  have htarget : MapsTo H (closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}) V := by
    intro z hz
    exact dma ⟨(hball z hz.1).1, hclosed hz⟩
  have hC1 : ContDiffOn ℝ 1 H (closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}) :=
    hG.comp (hP.of_le (by simp)).contDiffOn hclosed
  have tQT : ContDiffOn ℝ ∞ H (ball (0 : ℂ) r ∩ {z | 0 < z.im}) :=
    hGi.comp hP.contDiffOn hopen
  refine ⟨r, hr, hclosed, hopen, htarget, hC1, tQT, ?_⟩
  let S := ball (0 : aW) 1 ∩ O
  let S' := e ⁻¹' S
  let T := ball (0 : ℂ) r ∩ {z | 0 < z.im}
  have hS : IsOpen S := isOpen_ball.inter hO
  have hS' : IsOpen S' := hS.preimage e.continuous
  have hT : IsOpen T := isOpen_ball.inter (isOpen_lt continuous_const continuous_im)
  have hGe : ContDiffOn ℝ ∞ (G ∘ e) S' :=
    hGi.comp e.contDiff.contDiffOn (fun _ hz => hz)
  have heq' (z : ℂ) (hz : z ∈ S') :
      ahO (amD (G ∘ e)) z =
        bfp D (G ∘ e) z (amD (G ∘ e) z) :=
    jrQ D (hGi.contDiffAt (hS.mem_nhds hz)) (heq _ hz)
  intro z hz
  exact ols D hS' hT hGe
    (gsI p).contDiffOn hopen heq' hz
end PoincareMT.atB
end
end
section
noncomputable section
open Set Filter Complex Metric
open scoped Topology ContDiff
namespace PoincareMT.atB
open amO
theorem bsY {r : ℝ} (hr : 0 < r) :
    let K := closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}
    let U := ball (0 : ℂ) r ∩ {z | 0 < z.im}
    IsOpen U ∧ IsClosed K ∧ UniqueDiffOn ℝ K ∧ closure U = K := by
  let K := closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}
  let U := ball (0 : ℂ) r ∩ {z | 0 < z.im}
  have hU : IsOpen U := isOpen_ball.inter (isOpen_lt continuous_const continuous_im)
  have hK : IsClosed K := isClosed_closedBall.inter (isClosed_le continuous_const continuous_im)
  have hc : Convex ℝ K := (convex_closedBall (0 : ℂ) r).inter
    ((convex_Ici (0 : ℝ)).linear_preimage imCLM.toLinearMap)
  have hi : interior K = U := by
    dsimp [K, U]
    rw [interior_inter, interior_closedBall (0 : ℂ) hr.ne', interior_setOfPred_le_im]
  have hn : U.Nonempty := by
    refine ⟨((r / 2 : ℝ) : ℂ) * I, ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs,
        abs_of_pos (half_pos hr)]
      linarith
    · change 0 < (((r / 2 : ℝ) : ℂ) * I).im
      simp only [mul_im, ofReal_re, ofReal_im, I_im, I_re, mul_one, zero_mul, add_zero]
      exact half_pos hr
  have hni : (interior K).Nonempty := hi.symm ▸ hn
  refine ⟨hU, hK, uniqueDiffOn_convex hc hni, ?_⟩
  change closure U = K
  rw [← hi, hc.closure_interior_eq_closure_of_nonempty_interior hni, hK.closure_eq]
def aEQ {n : ℕ} (H : ℂ → EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (z : ℂ) : Fin n → ℂ :=
  aTt
    (fderivWithin ℝ H (closedBall (0 : ℂ) r ∩ {w | 0 ≤ w.im}) z 1) -
      I • aTt
        (fderivWithin ℝ H (closedBall (0 : ℂ) r ∩ {w | 0 ≤ w.im}) z I)
def gsK {n : ℕ} {g : RiemannianMetric n (EuclideanSpace ℝ (Fin n))}
    (D : aO g) (H : ℂ → EuclideanSpace ℝ (Fin n)) (r : ℝ) (z : ℂ) :
    (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) :=
  (-(2 : ℂ)⁻¹) •
    (bOS (ak2.ajw D (H z)
      (fderivWithin ℝ H (closedBall (0 : ℂ) r ∩ {w | 0 ≤ w.im}) z 1)) +
      I • bOS (ak2.ajw D (H z)
        (fderivWithin ℝ H (closedBall (0 : ℂ) r ∩ {w | 0 ≤ w.im}) z I)))
theorem jrY {n : ℕ}
    (H : ℂ → EuclideanSpace ℝ (Fin n)) (r : ℝ) (z : ℂ) :
    aEQ H r z = 0 ↔
      fderivWithin ℝ H (closedBall (0 : ℂ) r ∩ {w | 0 ≤ w.im}) z = 0 := by
  let T := fderivWithin ℝ H (closedBall (0 : ℂ) r ∩ {w | 0 ≤ w.im}) z
  simpa only [amD, T.fderiv, T, aEQ] using
    g9e T 0
theorem dzH {r : ℝ} {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) r ∩ {w | 0 < w.im}) :
    closedBall (0 : ℂ) r ∩ {w | 0 ≤ w.im} ∈ 𝓝 z := by
  apply mem_of_superset
    ((isOpen_ball.inter (isOpen_lt continuous_const continuous_im)).mem_nhds hz)
  intro w hw
  exact ⟨ball_subset_closedBall hw.1, (show 0 < w.im from hw.2).le⟩
theorem fdD {n : ℕ} {g : RiemannianMetric n (EuclideanSpace ℝ (Fin n))}
    (D : aO g) (H : ℂ → EuclideanSpace ℝ (Fin n)) {r : ℝ} {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) r ∩ {w | 0 < w.im}) :
    aEQ H r z = amD H z ∧
      gsK D H r z = bfp D H z := by
  simp only [aEQ, gsK,
    fderivWithin_of_mem_nhds (dzH hz), amD, bfp,
    and_self]
theorem olw
    {n : ℕ} {g : RiemannianMetric n (EuclideanSpace ℝ (Fin n))}
    (D : aO g) {H : ℂ → EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    (hH : ContDiffOn ℝ 1 H (closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im})) :
    ContinuousOn (aEQ H r) (closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}) ∧
      ContinuousOn (gsK D H r)
        (closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}) := by
  have hder := hH.continuousOn_fderivWithin (bsY hr).2.2.1 le_rfl
  have hc (v : ℂ) := hder.clm_apply (continuousOn_const (c := v))
  have hC := (ak2.bEz D).continuous.comp_continuousOn
    hH.continuousOn
  constructor
  · exact (aTt.continuous.comp_continuousOn (hc 1)).sub
      ((aTt.continuous.comp_continuousOn (hc I)).const_smul I)
  · exact ((bOS.continuous.comp_continuousOn (hC.clm_apply (hc 1))).add
      ((bOS.continuous.comp_continuousOn
        (hC.clm_apply (hc I))).const_smul I)).const_smul
        (-(2 : ℂ)⁻¹)
theorem tQY
    {n : ℕ} {g : RiemannianMetric n (EuclideanSpace ℝ (Fin n))}
    (D : aO g) {H : ℂ → EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hH : ContDiffOn ℝ ∞ H (ball (0 : ℂ) r ∩ {z | 0 < z.im}))
    (heq : ∀ z ∈ ball (0 : ℂ) r ∩ {w | 0 < w.im},
      ahO (amD H) z = bfp D H z (amD H z)) :
    ContDiffOn ℝ 1 (aEQ H r) (ball (0 : ℂ) r ∩ {z | 0 < z.im}) ∧
      ContDiffOn ℝ 1 (gsK D H r)
        (ball (0 : ℂ) r ∩ {z | 0 < z.im}) ∧
      ∀ z ∈ ball (0 : ℂ) r ∩ {w | 0 < w.im},
        ahO (aEQ H r) z =
          gsK D H r z (aEQ H r z) := by
  have hU : IsOpen (ball (0 : ℂ) r ∩ {z | 0 < z.im}) :=
    isOpen_ball.inter (isOpen_lt continuous_const continuous_im)
  refine ⟨(h4m hU hH).congr (fun z hz =>
      (fdD D H hz).1),
    (k2f D hU hH).congr (fun z hz =>
      (fdD D H hz).2), ?_⟩
  intro z hz
  have aaL : aEQ H r =ᶠ[𝓝 z] amD H := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact (fdD D H hw).1
  rw [show ahO (aEQ H r) z = ahO (amD H) z from
    congrArg bfo aaL.fderiv_eq,
    (fdD D H hz).1, (fdD D H hz).2]
  exact heq z hz
end PoincareMT.atB
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set MeasureTheory Complex Filter
open scoped Topology ContDiff SchwartzMap LineDeriv
namespace PoincareMT.avb
open amO
private theorem t20 (φ : 𝓢(ℂ, ℂ)) (v w : ℂ) :
    ∂_{v} (∂_{w} φ) = ∂_{w} (∂_{v} φ) := by
  ext z
  have hD : DifferentiableAt ℝ (fderiv ℝ φ) z :=
    ((φ.smooth 2).contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)
  change fderiv ℝ (fun y => fderiv ℝ φ y w) z v =
    fderiv ℝ (fun y => fderiv ℝ φ y v) z w
  rw [fderiv_clm_apply hD (differentiableAt_const w),
    fderiv_clm_apply hD (differentiableAt_const v)]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, fderiv_fun_const, Pi.zero_apply,
    zero_apply, map_zero, zero_add]
  exact ((φ.smooth 2).contDiffAt.isSymmSndFDerivAt (by norm_num)).eq v w
private theorem k4I (φ : 𝓢(ℂ, ℂ)) (v : ℂ)
    (hφ : HasCompactSupport φ) : HasCompactSupport (∂_{v} φ : 𝓢(ℂ, ℂ)) :=
  hφ.of_isClosed_subset (isClosed_tsupport _) (SchwartzMap.tsupport_lineDerivOp_subset v φ)
theorem t2i {u dx dy f : ℂ → ℂ} {U : Set ℂ}
    (hx : LocallyIntegrable dx volume) (hy : LocallyIntegrable dy volume)
    (aaj : ∀ φ : 𝓢(ℂ, ℂ), HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ z, φ z * dx z) = -(∫ z, fderiv ℝ φ z 1 * u z) ∧
      (∫ z, φ z * dy z) = -(∫ z, fderiv ℝ φ z I * u z))
    (heq : ∀ φ : 𝓢(ℂ, ℂ), HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ z, fderiv ℝ φ z 1 * dx z + fderiv ℝ φ z I * dy z) =
        -(∫ z, φ z * f z))
    (φ : 𝓢(ℂ, ℂ)) (hφ : HasCompactSupport φ) (hs : tsupport φ ⊆ U) :
    (∫ z, ahO φ z * (dx z - I * dy z)) =
      -(∫ z, φ z * ((2 : ℂ)⁻¹ * f z)) := by
  let px := ∂_{(1 : ℂ)} φ
  let py := ∂_{I} φ
  have t21 := SchwartzMap.tsupport_lineDerivOp_subset (1 : ℂ) φ
  have t22 := SchwartzMap.tsupport_lineDerivOp_subset I φ
  have hxy := (aaj py (k4I φ I hφ) (t22.trans hs)).1
  have hyx := (aaj px (k4I φ 1 hφ) (t21.trans hs)).2
  have hcomm (z : ℂ) : fderiv ℝ py z 1 = fderiv ℝ px z I := by
    exact congrArg (fun ψ : 𝓢(ℂ, ℂ) => ψ z) (t20 φ 1 I)
  simp_rw [hcomm] at hxy
  have g89 : (∫ z, fderiv ℝ φ z I * dx z) =
      (∫ z, fderiv ℝ φ z 1 * dy z) := hxy.trans hyx.symm
  have hi (v : ℂ) (d : ℂ → ℂ) (hd : LocallyIntegrable d volume) :
      Integrable (fun z => fderiv ℝ φ z v * d z) := by
    simpa only [SchwartzMap.lineDerivOp_apply_eq_fderiv, smul_eq_mul] using
      hd.integrable_smul_left_of_hasCompactSupport
        (∂_{v} φ : 𝓢(ℂ, ℂ)).continuous (k4I φ v hφ)
  have hpoint (z : ℂ) : ahO φ z * (dx z - I * dy z) =
      (2 : ℂ)⁻¹ * (fderiv ℝ φ z 1 * dx z + fderiv ℝ φ z I * dy z) +
        ((2 : ℂ)⁻¹ * I) * (fderiv ℝ φ z I * dx z - fderiv ℝ φ z 1 * dy z) := by
    simp only [ahO, bfo, smul_eq_mul, add_apply, smul_apply,
      ContinuousLinearMap.apply_apply]
    calc
      _ = (2 : ℂ)⁻¹ * (fderiv ℝ φ z 1 * dx z - I ^ 2 *
          (fderiv ℝ φ z I * dy z)) +
          ((2 : ℂ)⁻¹ * I) * (fderiv ℝ φ z I * dx z - fderiv ℝ φ z 1 * dy z) := by ring
      _ = _ := by rw [I_sq]; ring
  simp_rw [hpoint]
  rw [integral_add (f := fun z => (2 : ℂ)⁻¹ *
      (fderiv ℝ φ z 1 * dx z + fderiv ℝ φ z I * dy z))
    (g := fun z => ((2 : ℂ)⁻¹ * I) *
      (fderiv ℝ φ z I * dx z - fderiv ℝ φ z 1 * dy z))
    (((hi 1 dx hx).add (hi I dy hy)).const_mul _)
    (((hi I dx hx).sub (hi 1 dy hy)).const_mul _),
    integral_const_mul, integral_const_mul,
    integral_sub (hi I dx hx) (hi 1 dy hy), g89, sub_self, mul_zero, add_zero,
    heq φ hφ hs]
  calc
    _ = -(∫ z, (2 : ℂ)⁻¹ * (φ z * f z)) := by rw [integral_const_mul]; ring
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [] with z
      ring
private theorem t23 {b R : ℝ} (hb : b < 2) (x : ℂ) :
    IntegrableOn (fun z : ℂ => ‖x - z‖ ^ (-b)) (Metric.ball x R) ∧
      (∫ z in Metric.ball x R, ‖x - z‖ ^ (-b)) =
        ∫ z in Metric.ball (0 : ℂ) R, ‖z‖ ^ (-b) := by
  classical
  have hi : IntegrableOn (fun z : ℂ => ‖z‖ ^ (-b)) (Metric.ball 0 R) := by
    apply integrableOn_ball_of_norm_le_rpow (by simp) (C := 1) (α := b) (by simpa using hb)
    · filter_upwards [] with z
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), one_mul]
    · apply Measurable.aestronglyMeasurable
      fun_prop
  let k := (Metric.ball (0 : ℂ) R).indicator (fun z : ℂ => ‖z‖ ^ (-b))
  have hk : Integrable k := hi.integrable_indicator measurableSet_ball
  have aap (z : ℂ) : k (x - z) =
      (Metric.ball x R).indicator (fun w : ℂ => ‖x - w‖ ^ (-b)) z := by
    have hm : x - z ∈ Metric.ball (0 : ℂ) R ↔ z ∈ Metric.ball x R := by
      simp only [Metric.mem_ball, dist_eq_norm, sub_zero, norm_sub_rev]
    change (if x - z ∈ Metric.ball (0 : ℂ) R then ‖x - z‖ ^ (-b) else 0) = _
    rw [hm]
    rfl
  have adx : Integrable (fun z => k (x - z)) :=
    (Measure.measurePreserving_sub_left volume x).integrable_comp_emb
      (Homeomorph.subLeft x).measurableEmbedding |>.mpr hk
  constructor
  · rw [← integrable_indicator_iff measurableSet_ball]
    exact adx.congr (ae_of_all _ aap)
  · rw [← integral_indicator measurableSet_ball,
      ← integral_indicator measurableSet_ball]
    calc
      _ = ∫ z, k (x - z) := integral_congr_ae (ae_of_all _ fun z => (aap z).symm)
      _ = ∫ z, k z := integral_sub_left_eq_self k volume x
theorem t24 {b : ℝ} (hb : 1 < b) (hb2 : b < 2)
    {W h : ℂ → ℂ} {U : Set ℂ} {R : ℝ}
    (hW : LocallyIntegrable W volume) (hh : Integrable h)
    (hs : Function.support h ⊆ Metric.closedBall (0 : ℂ) R) (hU : IsOpen U)
    (aaj : ∀ ψ : 𝓢(ℂ, ℂ), HasCompactSupport ψ → tsupport ψ ⊆ U →
      (∫ z, ahO ψ z * W z) = -(∫ z, ψ z * h z))
    {p : ℂ} (hp : p ∈ U) :
    ∃ r > 0, ∃ A ≥ 0, ∃ C > 0, ∀ x ∈ Metric.ball p r,
      Integrable (fun w => ‖h w‖ * ‖w - x‖ ^ (1 - b)) →
      IntegrableOn (fun z => ‖x - z‖ ^ (-b) * ‖W z‖) (Metric.ball p r) ∧
      (∫ z in Metric.ball p r, ‖x - z‖ ^ (-b) * ‖W z‖) ≤
        A + C * ∫ w, ‖h w‖ * ‖w - x‖ ^ (1 - b) := by
  obtain ⟨r, hr, H, hH, _hhol, heq⟩ := opH hW hh hs hU aaj hp
  obtain ⟨C, hC, aQh⟩ := t25 hb hb2
  obtain ⟨B, hB⟩ := (isCompact_closedBall p (r / 2)).bddAbove_image
    hH.continuous.norm.continuousOn
  let B' := max B 0
  let K := ∫ z in Metric.ball (0 : ℂ) r, ‖z‖ ^ (-b)
  have hK : 0 ≤ K := integral_nonneg fun z => Real.rpow_nonneg (norm_nonneg z) _
  refine ⟨r / 2, by positivity, B' * K, mul_nonneg (le_max_right _ _) hK, C, hC, ?_⟩
  intro x hx hw
  have hsub : Metric.ball p (r / 2) ⊆ Metric.ball x r := by
    intro z hz
    have hx' := Metric.mem_ball.mp hx
    have hz' := Metric.mem_ball.mp hz
    apply Metric.mem_ball.mpr
    calc
      dist z x ≤ dist z p + dist p x := dist_triangle _ _ _
      _ < r := by rw [dist_comm p x]; linarith
  obtain ⟨hki, hke⟩ := t23 hb2 x (R := r)
  have opP := hki.mono_set hsub
  have bV5 : (∫ z in Metric.ball p (r / 2), ‖x - z‖ ^ (-b)) ≤ K := by
    dsimp only [K]
    rw [← hke]
    apply setIntegral_mono_set hki
      (ae_of_all _ fun z => Real.rpow_nonneg (norm_nonneg _) _) hsub.eventuallyLE
  obtain ⟨hpi, hpe⟩ := aQh h x hh.aestronglyMeasurable hw
  have hHi : IntegrableOn (fun z => ‖x - z‖ ^ (-b) * ‖H z‖)
      (Metric.ball p (r / 2)) := by
    apply Integrable.mul_bdd (c := B') opP hH.continuous.norm.aestronglyMeasurable.restrict
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    rw [Real.norm_eq_abs, abs_norm]
    exact (hB ⟨z, Metric.ball_subset_closedBall hz, rfl⟩).trans (le_max_left B 0)
  have bpX : (∫ z in Metric.ball p (r / 2), ‖x - z‖ ^ (-b) * ‖H z‖) ≤ B' * K := by
    calc
      _ ≤ ∫ z in Metric.ball p (r / 2), ‖x - z‖ ^ (-b) * B' := by
        apply integral_mono_ae hHi (opP.mul_const B')
        filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
        exact mul_le_mul_of_nonneg_left
          ((hB ⟨z, Metric.ball_subset_closedBall hz, rfl⟩).trans (le_max_left B 0))
          (Real.rpow_nonneg (norm_nonneg _) _)
      _ = B' * ∫ z in Metric.ball p (r / 2), ‖x - z‖ ^ (-b) := by
        rw [integral_mul_const, mul_comm]
      _ ≤ B' * K := mul_le_mul_of_nonneg_left bV5 (le_max_right _ _)
  have cQ : Metric.ball p (r / 2) ⊆ Metric.ball p r :=
    Metric.ball_subset_ball (by linarith)
  have hbound : ∀ᵐ z ∂volume.restrict (Metric.ball p (r / 2)),
      ‖x - z‖ ^ (-b) * ‖W z‖ ≤
        ‖x - z‖ ^ (-b) * ‖av2 h z‖ + ‖x - z‖ ^ (-b) * ‖H z‖ := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset cQ heq] with z hz
    rw [hz, ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hWi : IntegrableOn (fun z => ‖x - z‖ ^ (-b) * ‖W z‖)
      (Metric.ball p (r / 2)) := by
    apply (hpi.integrableOn.add hHi).mono' ?_ ?_
    · exact ((by fun_prop : Measurable (fun z : ℂ => ‖x - z‖ ^ (-b))).aestronglyMeasurable.mul
        hW.aestronglyMeasurable.norm).restrict
    · filter_upwards [hbound] with z hz
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
        (Real.rpow_nonneg (norm_nonneg _) _) (norm_nonneg _))]
      exact hz
  refine ⟨hWi, ?_⟩
  calc
    _ ≤ ∫ z in Metric.ball p (r / 2),
        ‖x - z‖ ^ (-b) * ‖av2 h z‖ + ‖x - z‖ ^ (-b) * ‖H z‖ :=
      integral_mono_ae hWi (hpi.integrableOn.add hHi) hbound
    _ = (∫ z in Metric.ball p (r / 2), ‖x - z‖ ^ (-b) * ‖av2 h z‖) +
        ∫ z in Metric.ball p (r / 2), ‖x - z‖ ^ (-b) * ‖H z‖ :=
      integral_add hpi.integrableOn hHi
    _ ≤ (∫ z, ‖x - z‖ ^ (-b) * ‖av2 h z‖) + B' * K := by
      apply add_le_add _ bpX
      exact setIntegral_le_integral hpi (ae_of_all _ fun z =>
        mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (norm_nonneg _))
    _ ≤ _ := by linarith only [hpe]
end PoincareMT.avb
end
section
set_option backward.isDefEq.respectTransparency true
open Set Metric MeasureTheory Complex Filter
open scoped Topology
namespace PoincareMT.avb
open amO
private theorem oqI {a r δ : ℝ} (ha : 1 < a)
    (hr : 0 ≤ r) (hδ : 0 < δ) (hrδ : r ≤ δ) :
    r⁻¹ ≤ δ ^ (a - 1) * r ^ (-a) := by
  rcases hr.eq_or_lt with rfl | hr
  · simp only [inv_zero]
    positivity
  calc
    r⁻¹ = r ^ (a - 1) * r ^ (-a) := by
      rw [← Real.rpow_add hr, show a - 1 + -a = -1 by ring, Real.rpow_neg_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hr.le hrδ (by linarith)) (Real.rpow_nonneg hr.le _)
theorem t5m {a : ℝ} (ha : 1 < a) {h : ℂ → ℂ}
    (hh : Integrable h) (x : ℂ)
    (hw : Integrable (fun w => ‖h w‖ * ‖x - w‖ ^ (-a))) :
    Integrable (fun w => (x - w)⁻¹ * h w) := by
  apply (hh.norm.add hw).mono'
    ((measurable_const.sub measurable_id).inv.aestronglyMeasurable.mul hh.1)
  filter_upwards [] with w
  have hi : ‖x - w‖⁻¹ ≤ 1 + ‖x - w‖ ^ (-a) := by
    by_cases hr : ‖x - w‖ ≤ 1
    · have h := oqI ha (norm_nonneg _) zero_lt_one hr
      simp only [Real.one_rpow, one_mul] at h
      linarith
    · have h1 : 1 ≤ ‖x - w‖ := le_of_lt (lt_of_not_ge hr)
      have h2 := (inv_le_one₀ (zero_lt_one.trans_le h1)).mpr h1
      exact h2.trans (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _))
  change ‖(x - w)⁻¹ * h w‖ ≤ ‖h w‖ + ‖h w‖ * ‖x - w‖ ^ (-a)
  simp only [norm_mul, norm_inv]
  have hi' := mul_le_mul_of_nonneg_right hi (norm_nonneg (h w))
  nlinarith only [hi']
private theorem t5n {δ : ℝ} (hδ : 0 < δ)
    {h : ℂ → ℂ} (hh : Integrable h) (x : ℂ) :
    Integrable (fun w => bxY δ (x - w) * h w) := by
  apply (hh.norm.const_mul δ⁻¹).mono'
    (((gsV hδ).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hh.1)
  filter_upwards [] with w
  change ‖bxY δ (x - w) * h w‖ ≤ δ⁻¹ * ‖h w‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (h4X hδ _)
    (norm_nonneg _)
private theorem t5o {δ : ℝ} (hδ : 0 < δ)
    {h : ℂ → ℂ} (hh : Integrable h) :
    Continuous (c9C δ h) := by
  have hk := gsV hδ
  have hi : Continuous (fun x : ℂ => ∫ w, bxY δ (x - w) * h w) := by
    apply continuous_of_dominated (bound := fun w => δ⁻¹ * ‖h w‖)
    · intro x
      exact (hk.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hh.1
    · intro x
      filter_upwards [] with w
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (h4X hδ _)
        (norm_nonneg _)
    · exact hh.norm.const_mul _
    · exact ae_of_all _ fun w =>
        (hk.comp (continuous_id.sub continuous_const)).mul continuous_const
  simpa +instances only [c9C, smul_eq_mul] using!
    hi.const_mul (Real.pi : ℂ)⁻¹
theorem t5p {a δ B : ℝ}
    (ha : 1 < a) (hδ : 0 < δ) {h : ℂ → ℂ} (hh : Integrable h) (x : ℂ)
    (hw : Integrable (fun w => ‖h w‖ * ‖x - w‖ ^ (-a)))
    (hb : (∫ w, ‖h w‖ * ‖x - w‖ ^ (-a)) ≤ B) :
    ‖av2 h x - c9C δ h x‖ ≤
      (2 / Real.pi) * δ ^ (a - 1) * B := by
  have h0 := t5m ha hh x hw
  have h1 := t5n hδ hh x
  let G := fun w => ((x - w)⁻¹ - bxY δ (x - w)) * h w
  have hi : Integrable G := by
    simpa +instances only [G, sub_mul, Pi.sub_apply] using! h0.sub h1
  have hpoint (w : ℂ) : ‖G w‖ ≤
      (2 * δ ^ (a - 1)) * (‖h w‖ * ‖x - w‖ ^ (-a)) := by
    have hk := omQ hδ (x - w)
    by_cases hr : ‖x - w‖ < δ
    · rw [indicator_of_mem (mem_ball_zero_iff.mpr hr)] at hk
      have hp := oqI ha (norm_nonneg _) hδ hr.le
      calc
        ‖G w‖ = ‖(x - w)⁻¹ - bxY δ (x - w)‖ * ‖h w‖ := norm_mul _ _
        _ ≤ (2 * ‖x - w‖⁻¹) * ‖h w‖ := mul_le_mul_of_nonneg_right hk (norm_nonneg _)
        _ ≤ (2 * (δ ^ (a - 1) * ‖x - w‖ ^ (-a))) * ‖h w‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by norm_num)) (norm_nonneg _)
        _ = _ := by ring
    · have heq := omU hδ (le_of_not_gt hr)
      simp only [G, heq, sub_self, zero_mul, norm_zero]
      positivity
  have hbound : ‖∫ w, G w‖ ≤ (2 * δ ^ (a - 1)) * B := by
    calc
      _ ≤ ∫ w, ‖G w‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ w, (2 * δ ^ (a - 1)) * (‖h w‖ * ‖x - w‖ ^ (-a)) :=
        integral_mono_ae hi.norm (hw.const_mul _) (ae_of_all _ hpoint)
      _ = (2 * δ ^ (a - 1)) * ∫ w, ‖h w‖ * ‖x - w‖ ^ (-a) := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)
  have heq : av2 h x - c9C δ h x =
      (Real.pi : ℂ)⁻¹ * ∫ w, G w := by
    rw [av2, c9C]
    simp only [smul_eq_mul, G, sub_mul, integral_sub h0 h1]
    ring
  rw [heq, norm_mul, norm_inv, norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  calc
    _ ≤ Real.pi⁻¹ * ((2 * δ ^ (a - 1)) * B) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = _ := by ring
theorem t2l {a B : ℝ} (ha : 1 < a)
    {h : ℂ → ℂ} (hh : Integrable h) {U : Set ℂ}
    (hw : ∀ x ∈ U, Integrable (fun w => ‖h w‖ * ‖x - w‖ ^ (-a)))
    (hb : ∀ x ∈ U, (∫ w, ‖h w‖ * ‖x - w‖ ^ (-a)) ≤ B) :
    ContinuousOn (av2 h) U := by
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hδ (n : ℕ) : 0 < δ n := by dsimp only [δ]; positivity
  have k29 : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hp := k29.rpow_const_nhds_zero (by linarith : 0 < a - 1)
  have hlim : Tendsto (fun n => (2 / Real.pi) * δ n ^ (a - 1) * B) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using (hp.const_mul (2 / Real.pi)).mul_const B
  have hu : TendstoUniformlyOn (fun n => c9C (δ n) h)
      (av2 h) atTop U := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [hlim.eventually (Iio_mem_nhds hε)] with n hn x hx
    rw [dist_eq_norm]
    exact (t5p ha (hδ n) hh x (hw x hx) (hb x hx)).trans_lt hn
  apply hu.continuousOn
  exact (Eventually.of_forall fun n =>
    (t5o (hδ n) hh).continuousOn).frequently
end PoincareMT.avb
end
section
noncomputable section
open Set Filter Bundle
open scoped Manifold ContDiff Bundle Topology
namespace Poincare.Manifold
variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
theorem nLE
    {X : ℝ → (x : M) → TangentSpace (𝓡 n) x}
    {f : M → ℝ} {γ : ℝ → M} {t : ℝ}
    (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) f (γ t))
    (hγ : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 n) γ t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (γ t)))) :
    HasDerivAt (fun r => f (γ r)) (mvfderiv (𝓡 n) f (γ t) (X t (γ t))) t := by
  have hd := (hasMFDerivAt_iff_hasFDerivAt.mp (hf.hasMFDerivAt.comp t hγ)).hasDerivAt
  change HasDerivAt (fun r => f (γ r))
    (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f (γ t) ((1 : ℝ) • X t (γ t))) t at hd
  simpa [mvfderiv, NormedSpace.fromTangentSpace] using hd
theorem soH
    {X : ℝ → (x : M) → TangentSpace (𝓡 n) x}
    {f : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) 1 f)
    {γ : ℝ → M} {s t A : ℝ}
    (hγ : ∀ r ∈ uIcc s t, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 n) γ r
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X r (γ r))))
    (hbound : ∀ r ∈ uIcc s t, |mvfderiv (𝓡 n) f (γ r) (X r (γ r))| ≤ A) :
    |f (γ t) - f (γ s)| ≤ A * |t - s| := by
  have h := (convex_uIcc s t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r hr => (nLE
      (hf.mdifferentiable (by simp) (γ r)) (hγ r hr)).hasDerivWithinAt)
    (fun r hr => by simpa only [Real.norm_eq_abs] using hbound r hr)
    left_mem_uIcc right_mem_uIcc
  simpa only [Real.norm_eq_abs] using h
theorem soI
    {X : ℝ → (x : M) → TangentSpace (𝓡 n) x}
    {f : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) 1 f)
    (kZ : IsProperMap f) (x : M)
    {a b s A : ℝ} (hs : s ∈ Icc a b) (hA : 0 ≤ A)
    (hbound : ∀ t ∈ Icc a b, ∀ y : M, |mvfderiv (𝓡 n) f y (X t y)| ≤ A) :
    ∃ K : Set M, IsCompact K ∧ ∀ (I : Set ℝ), IsOpen I → Convex ℝ I → s ∈ I →
      ∀ (γ : ℝ → M), γ s = x →
        ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ I →
        (∀ t ∈ I, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 n) γ t
          ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (γ t)))) →
        ∀ t ∈ I ∩ Icc a b, γ t ∈ K := by
  refine ⟨f ⁻¹' Icc (f x - A * (b - a)) (f x + A * (b - a)),
    kZ.isCompact_preimage isCompact_Icc, ?_⟩
  intro I _ hcI hsI γ oC _ hγ t ht
  have soJ : uIcc s t ⊆ I := hcI.ordConnected.uIcc_subset hsI ht.1
  have acW : uIcc s t ⊆ Icc a b := uIcc_subset_Icc hs ht.2
  have h := soH hf
    (fun r hr => hγ r (soJ hr)) (fun r hr => hbound r (acW hr) (γ r))
  rw [oC] at h
  have htime : |t - s| ≤ b - a :=
    abs_le.mpr ⟨by linarith [hs.2, ht.2.1], by linarith [hs.1, ht.2.2]⟩
  have aq1 := abs_le.mp (h.trans (mul_le_mul_of_nonneg_left htime hA))
  exact ⟨by linarith [aq1.1], by linarith [aq1.2]⟩
variable [IsManifold (𝓡 n) ∞ M] [T2Space M]
theorem nLB
    {J : Set ℝ} (hJ : IsOpen J) (hcJ : Convex ℝ J)
    {X : ℝ → (x : M) → TangentSpace (𝓡 n) x}
    (hX : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 n)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun tx : ℝ × M => (⟨tx.2, X tx.1 tx.2⟩ : TangentBundle (𝓡 n) M))
      (J ×ˢ univ))
    {f : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) 1 f) (kZ : IsProperMap f)
    (hbound : ∀ a b : ℝ, a ≤ b → Icc a b ⊆ J → ∃ A : ℝ, 0 ≤ A ∧
      ∀ t ∈ Icc a b, ∀ x : M, |mvfderiv (𝓡 n) f x (X t x)| ≤ A) :
    ∃ E : ℝ → ℝ → M → M,
      (∀ s ∈ J, ∀ x, E s s x = x) ∧
      (∀ s ∈ J, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞
        (fun p : ℝ × M => E s p.1 p.2) (J ×ˢ univ)) ∧
      (∀ s ∈ J, ∀ x, ∀ t ∈ J, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 n) (fun r => E s r x) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (E s t x)))) ∧
      (∀ s ∈ J, ∀ t ∈ J, ∀ r ∈ J, ∀ x, E t r (E s t x) = E s r x) ∧
      (∀ s ∈ J, ∀ t ∈ J, Function.LeftInverse (E t s) (E s t) ∧
        Function.RightInverse (E t s) (E s t)) := by
  apply jdT hJ hcJ hX
  intro s _ x a b hs hab
  obtain ⟨A, hA, soK⟩ := hbound a b (hs.1.trans hs.2) hab
  exact soI hf kZ x hs hA soK
theorem soL
    {f : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (kZ : IsProperMap f)
    {X : (x : M) → TangentSpace (𝓡 n) x}
    (hX : ContMDiff (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% X))
    (lB : ∀ x, mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x (X x) = 1) :
    ∃ Φ : ℝ → M → M,
      (∀ x, Φ 0 x = x) ∧
      (∀ x, IsMIntegralCurve (I := 𝓡 n) (fun t => Φ t x) X) ∧
      (∀ s t x, Φ (s + t) x = Φ s (Φ t x)) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ (Function.uncurry Φ) ∧
      ∀ t x, f (Φ t x) = f x + t := by
  have hdf (x : M) : mvfderiv (𝓡 n) f x (X x) = 1 := by
    simpa [mvfderiv, NormedSpace.fromTangentSpace]
      using lB x
  have hsmooth : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 n)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun tx : ℝ × M => (⟨tx.2, X tx.2⟩ : TangentBundle (𝓡 n) M)) (univ ×ˢ univ) :=
    (hX.comp contMDiff_snd).contMDiffOn
  obtain ⟨E, hi, hs, cNW, _, _⟩ :=
    nLB isOpen_univ convex_univ
      hsmooth (hf.of_le (by simp)) kZ
      (fun _ _ _ _ => ⟨1, zero_le_one, fun _ _ x => by rw [hdf x, abs_one]⟩)
  let Φ : ℝ → M → M := E 0
  have oC : ∀ x, Φ 0 x = x := hi 0 (mem_univ 0)
  have aak : ∀ x, IsMIntegralCurve (I := 𝓡 n) (fun t => Φ t x) X :=
    fun x t => cNW 0 (mem_univ 0) x t (mem_univ t)
  refine ⟨Φ, oC, aak, ?_, ?_, ?_⟩
  · intro s t x
    have he := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0)
      (hX.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp))
      ((aak x).comp_add t) (aak (Φ t x)) (by
        simp only [Function.comp_apply, zero_add, oC])
    exact congrFun he s
  · apply contMDiffOn_univ.mp
    simpa only [univ_prod_univ, Φ, Function.uncurry] using! hs 0 (mem_univ 0)
  · intro t x
    have hd (r : ℝ) : HasDerivAt (fun u => f (Φ u x) - u) 0 r := by
      have h := nLE
        (X := fun _ => X) (γ := fun u => Φ u x) (t := r)
        (hf.mdifferentiable (by simp) (Φ r x)) (aak x r)
      rw [hdf] at h
      simpa only [sub_self, Pi.sub_apply, id_eq] using! h.sub (hasDerivAt_id r)
    have he := is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt)
      (fun r => (hd r).deriv) t 0
    simp only [oC, sub_zero] at he
    linarith
end Poincare.Manifold
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Filter Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [ConnectedSpace M]
theorem yz5
    {K : oz n M} (S : afq K)
    (P : agf K) :
    ∃ V : ℝ, 0 ≤ V ∧ V < bFY n ∧
      ∀ τ : ℝ, 0 < τ →
        Tendsto (fun k ↦ bjB K.flow 0 S.reference (S.scale k * τ))
          atTop (𝓝 V) := by
  obtain ⟨A⟩ := P.structural
  have hscalar := (A.structural M K).ahx (-1 / 2) (by norm_num) S.reference
  obtain ⟨V, hV0, hVE, _, hlim⟩ :=
    yz6 K.flow P.cAZ
      S.reference S.reference hscalar
  exact ⟨V, hV0, hVE, hlim S.scale S.fkc⟩
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.bY
variable {M : Type} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [ConnectedSpace M]
theorem yHA [CompactSpace M]
    (F : bY 3 M (Iic 0)) (P : auG) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : M, (F.connection 0).aF x ≤ B := by
  have hcont : Continuous (F.connection 0).aF := by
    apply continuousOn_univ.mp
    exact (P.azp M (Iic 0) F).continuousOn.comp
      (f := fun x : M => (0, x))
      (continuous_const.prodMk continuous_id).continuousOn
      (fun x _ => ⟨by simp, mem_univ x⟩)
  obtain ⟨B, hB⟩ := isCompact_univ.bddAbove_image hcont.continuousOn
  exact ⟨max B 0, le_max_right _ _, fun x =>
    (hB (mem_image_of_mem _ (mem_univ x))).trans (le_max_left _ _)⟩
end PoincareMT.bY
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxHeartbeats 800000
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.axa
open Set
theorem p5C
    {T' T : ℝ}
    (H : axa 3 T' T)
    (P : auG)
    (a b : ℝ) (ha : T' < a) (hb : b < T)
    (A : ℝ) (hA : 0 < A) (m : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ k in Filter.atTop,
      let C := H.sequence.carrier k
      let F := H.sequence.flow k
      letI : TopologicalSpace C.carrier := C.topologicalSpace
      letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) C.carrier := C.chartedSpace
      letI : IsManifold (𝓡 3) ∞ C.carrier := C.isManifold
      ∀ t ∈ Icc a b, ∀ x ∈ F.awj t A,
        (F.flow.connection t).aah m x ≤ D := by
  obtain ⟨KA, hKA, fZ9⟩ := H.cmZ A hA
  obtain ⟨K4, hK4, iCH⟩ := H.cmZ (4 * A) (by positivity)
  let L : ℝ := (3 : ℝ) ^ 3 * KA
  let K0 : ℝ := K4 + 1
  let l2 : ℝ := Real.log 2
  let q : ℝ := min (a - T') (min (1 / K0) (l2 / (L + 1)))
  let δ : ℝ := q / 2
  have hK0 : 0 < K0 := by dsimp [K0]; linarith
  have hl2 : 0 < l2 := Real.log_pos (by norm_num)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hq : 0 < q := by
    dsimp [q]
    exact lt_min (by linarith) (lt_min (by positivity) (by positivity))
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hδa : δ < a - T' := by
    have hq' : q ≤ a - T' := min_le_left _ _
    dsimp [δ]
    linarith
  have hδK : δ ≤ 1 / K0 := by
    have hq' : q ≤ 1 / K0 :=
      le_trans (min_le_right _ _) (min_le_left _ _)
    dsimp [δ]
    linarith
  have hδL : L * δ ≤ l2 := by
    have hq' : q ≤ l2 / (L + 1) :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    have bj8 : L * q ≤ l2 := by
      calc
        L * q ≤ L * (l2 / (L + 1)) := mul_le_mul_of_nonneg_left hq' hL
        _ ≤ (L + 1) * (l2 / (L + 1)) := by
          gcongr
          linarith
        _ = l2 := by field_simp
    dsimp [δ]
    nlinarith
  obtain ⟨Cderiv, d7v, axL⟩ :=
    P.bfE m K0 1 (4 * A)
      hK0 (by norm_num) (by positivity)
  refine ⟨Cderiv / δ ^ ((m : ℝ) / 2), by positivity, ?_⟩
  filter_upwards [fZ9, iCH,
    H.mdy (4 * A) (by positivity)] with k hkA hk4 edP
  let C := H.sequence.carrier k
  let F := H.sequence.flow k
  let : TopologicalSpace C.carrier := C.topologicalSpace
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) C.carrier := C.chartedSpace
  let : IsManifold (𝓡 3) ∞ C.carrier := C.isManifold
  let : T2Space C.carrier := C.t2Space
  let : SecondCountableTopology C.carrier := C.abd
  change ∀ t ∈ Icc a b, ∀ x ∈ F.awj t A,
    (F.flow.connection t).aah m x ≤ Cderiv / δ ^ ((m : ℝ) / 2)
  intro t ht x hx
  have htI : t ∈ Ioo T' T := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have aBW : t - δ ∈ Ioo T' T := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hshift : (fun u : ℝ ↦ u + (t - δ)) '' Icc 0 δ ⊆ Ioo T' T := by
    rintro _ ⟨u, hu, rfl⟩
    constructor <;> dsimp <;> linarith [hu.1, hu.2, aBW.1, htI.2]
  have edQ : (Icc (0 : ℝ) δ).Nontrivial :=
    ⟨0, ⟨le_rfl, hδ.le⟩, δ, ⟨hδ.le, le_rfl⟩, (ne_of_gt hδ).symm⟩
  let Ft := PoincareMT.bY.translate F.flow (t - δ) hshift
    Set.ordConnected_Icc edQ
  have hcompact : IsCompact (closure ((Ft.metric 0).ball F.base (4 * A))) := by
    rw [PoincareMT.bY.ffB F.flow (t - δ) hshift
      Set.ordConnected_Icc edQ 0]
    simpa only [anZ.awj, d5.bXB, zero_add] using
      edP (t - δ) aBW
  have kq : ∀ u ∈ Icc 0 δ, ∀ y ∈ (Ft.metric 0).ball F.base (4 * A),
      (Ft.connection u).iQ y ≤ K0 := by
    intro u hu y hy
    have hty : y ∈ F.awj (t - δ) (4 * A) := by
      change y ∈ (F.flow.metric (t - δ)).ball F.base (4 * A)
      simpa [Ft, PoincareMT.bY.translate] using hy
    exact le_trans (hk4 (t - δ) aBW (u + (t - δ))
      (hshift ⟨u, hu, rfl⟩) y hty) (by dsimp [K0]; linarith)
  have hderiv := axL C.carrier δ hδ hδK Ft F.base hcompact kq
    δ ⟨hδ, le_rfl⟩
  have m5 : ∀ u ∈ Ioo T' T, ∀ y ∈ F.awj t A,
      ∀ v : C.tangent y,
        |(F.flow.connection u).e4 y v v| ≤ L * (F.flow.metric u).inner y v v := by
    intro u hu y hy v
    have hQ : 0 ≤ (F.flow.metric u).inner y v v := by
      by_cases hv : v = 0
      · subst v; simp
      · exact ((F.flow.metric u).pos y v hv).le
    have hnorm := (F.flow.connection u).bxt y v
    have hdim : Module.finrank ℝ (TangentSpace (𝓡 3) y) = 3 := finrank_euclideanSpace_fin
    simp only [Fintype.card_fin, hdim] at hnorm
    exact hnorm.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hkA t htI u hu y hy) (by positivity)) hQ)
  have hball := F.flow.d7o (convex_Ioo T' T)
    (Set.Subset.refl _) F.base A L (s := t) (t := t - δ) htI aBW m5
  have hx2 : x ∈ (F.flow.metric (t - δ)).ball F.base (2 * A) := by
    have hx' := hball hx
    change (F.flow.metric (t - δ)).edist F.base x < ENNReal.ofReal (2 * A)
    have hexp : Real.exp (L * δ) ≤ 2 := by
      rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      exact Real.exp_le_exp.mpr hδL
    have hrad : Real.exp (L * δ) * A ≤ 2 * A := by nlinarith
    have habs : |t - δ - t| = δ := by
      rw [show t - δ - t = -δ by ring, abs_neg, abs_of_pos hδ]
    rw [habs] at hx'
    exact lt_of_lt_of_le hx' (ENNReal.ofReal_le_ofReal hrad)
  have hx2' : x ∈ (Ft.metric 0).ball F.base (4 * A / 2) := by
    rw [PoincareMT.bY.ffB F.flow (t - δ) hshift
      Set.ordConnected_Icc edQ 0, zero_add]
    simpa only [show 4 * A / 2 = 2 * A by ring] using hx2
  have h := hderiv x hx2'
  change (F.flow.connection (δ + (t - δ))).aah m x ≤ _ at h
  rwa [show δ + (t - δ) = t by ring] at h
theorem yEE
    {T' T : ℝ}
    (H : axa 3 T' T)
    (P : auG)
    (a b : ℝ) (ha : T' < a) (hb : b < T)
    (A : ℝ) (hA : 0 < A) (m : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ k in Filter.atTop,
      let C := H.sequence.carrier k
      let F := H.sequence.flow k
      letI : TopologicalSpace C.carrier := C.topologicalSpace
      letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) C.carrier := C.chartedSpace
      letI : IsManifold (𝓡 3) ∞ C.carrier := C.isManifold
      ∀ s ∈ Ioo T' T, ∀ t ∈ Icc a b, ∀ x ∈ F.awj s A,
        (F.flow.connection t).aah m x ≤ D := by
  obtain ⟨B, hB, aor⟩ := H.mdz A hA
  obtain ⟨D, hD, hbound⟩ :=
    H.p5C
      P a b ha hb B hB m
  refine ⟨D, hD, ?_⟩
  filter_upwards [aor, hbound] with k mdA bV5
  dsimp only at bV5 ⊢
  intro s hs t ht x hx
  exact bV5 t ht x (mdA s hs t ⟨by linarith [ht.1], by linarith [ht.2]⟩ hx)
theorem yEF
    {T' T : ℝ}
    (H : axa 3 T' T)
    (P : auG)
    {I : Set ℝ} (bF6 : IsCompact I) (hI : I ⊆ Ioo T' T)
    (A : ℝ) (hA : 0 < A) (m : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ k in Filter.atTop,
      let C := H.sequence.carrier k
      let F := H.sequence.flow k
      letI : TopologicalSpace C.carrier := C.topologicalSpace
      letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) C.carrier := C.chartedSpace
      letI : IsManifold (𝓡 3) ∞ C.carrier := C.isManifold
      ∀ t ∈ I, ∀ x ∈ F.azx A,
        (F.flow.connection t).aah m x ≤ D := by
  rcases eq_empty_or_nonempty I with rfl | iCI
  · refine ⟨1, by norm_num, Filter.Eventually.of_forall ?_⟩
    intro k
    dsimp
    intro t ht
    exact False.elim ht
  obtain ⟨tmin, htmin, hmin⟩ :=
    bF6.exists_isMinOn iCI continuousOn_id
  obtain ⟨tmax, htmax, hmax⟩ :=
    bF6.exists_isMaxOn iCI continuousOn_id
  let a : ℝ := (T' + tmin) / 2
  let b : ℝ := (T + tmax) / 2
  have ha : T' < a := by
    dsimp [a]
    linarith [(hI htmin).1, H.aTF.1]
  have hb : b < T := by
    dsimp [b]
    linarith [(hI htmax).2, H.aTF.2]
  have hIcc : I ⊆ Icc a b := by
    intro t ht
    have hleft : tmin ≤ t := by simpa using hmin ht
    have hright : t ≤ tmax := by simpa using hmax ht
    dsimp [a, b]
    constructor <;> linarith [(hI ht).1, (hI ht).2, (hI htmin).1, (hI htmax).2]
  obtain ⟨D, hD, hbound⟩ :=
    H.yEE
      P a b ha hb A hA m
  refine ⟨D, hD, ?_⟩
  filter_upwards [hbound] with k hk
  dsimp only at hk ⊢
  intro t ht x hx
  exact hk 0 ⟨H.aTF.1, H.aTF.2⟩ t (hIcc ht) x hx
theorem yEG
    {T' T : ℝ}
    (H : axa 3 T' T)
    (P : auG)
    (A : ℝ) (hA : 0 < A) (m : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ k in Filter.atTop,
      let C := H.sequence.carrier k
      let F := H.sequence.flow k
      letI : TopologicalSpace C.carrier := C.topologicalSpace
      letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) C.carrier := C.chartedSpace
      letI : IsManifold (𝓡 3) ∞ C.carrier := C.isManifold
      ∀ x ∈ F.azx A,
        (F.flow.connection 0).aah m x ≤ D := by
  obtain ⟨D, hD, hbound⟩ :=
    H.p5C
      P 0 0 H.aTF.1 H.aTF.2 A hA m
  refine ⟨D, hD, ?_⟩
  filter_upwards [hbound] with k hk
  exact hk 0 ⟨le_rfl, le_rfl⟩
end PoincareMT.axa
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT
theorem mdw
    {kappa : ℝ} (S : ami kappa)
    (P : auG)
    (hlocal : eyL S) :
    bwv S := by
  intro r hr
  obtain ⟨C, hC, hbound⟩ := hlocal r hr
  refine ⟨C, hC, ?_⟩
  intro k
  let B := S.term k
  let Crr := B.carrier
  letI : TopologicalSpace Crr.carrier := Crr.topologicalSpace
  letI : MeasurableSpace Crr.carrier := Crr.measurableSpace
  letI : BorelSpace Crr.carrier := Crr.borelSpace
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Crr.carrier := Crr.chartedSpace
  letI : IsManifold (𝓡 3) ∞ Crr.carrier := Crr.isManifold
  letI : T2Space Crr.carrier := Crr.t2Space
  letI : T3Space Crr.carrier := Crr.t3Space
  letI : SecondCountableTopology Crr.carrier := Crr.abd
  letI : ConnectedSpace Crr.carrier := B.connectedSpace
  change ∀ t : ℝ, t ≤ 0 → ∀ x : Crr.carrier,
    x ∈ Crr.bXB (B.flow.flow.metric 0) B.base r →
      |(B.flow.flow.connection t).iQ x| ≤ C
  intro t ht x hx
  rw [abs_of_nonneg (show 0 ≤ (B.flow.flow.connection t).iQ x from
    Real.sqrt_nonneg _)]
  exact (P.bmQ Crr.carrier B.flow t 0 ht le_rfl x).trans
    (hbound k x hx)
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT
variable {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [ConnectedSpace M]
theorem yFu
    (P : auG) (K : oz 3 M)
    (p : M) {δ B r : ℝ} (hδ : 0 ≤ δ)
    (hbound : ∀ t ∈ Icc (-δ) 0, ∀ x ∈ (K.flow.metric 0).ball p r,
      (K.flow.connection t).iQ x ≤ B) :
    m7 (K.flow.metric (-δ)) ((K.flow.metric (-δ)).ball p r) ≤
      ENNReal.ofReal (Real.exp (27 * B * δ)) ^ 3 *
        m7 (K.flow.metric 0) ((K.flow.metric 0).ball p r) := by
  let U := (K.flow.metric 0).ball p r
  let c := Real.exp (27 * B * δ)
  have hc : 0 < c := Real.exp_pos _
  have hzero : (0 : ℝ) ∈ Icc (-δ) 0 := ⟨by linarith, le_rfl⟩
  have aBW : -δ ∈ Icc (-δ) 0 := ⟨le_rfl, neg_nonpos.mpr hδ⟩
  have m5 (t : ℝ) (ht : t ∈ Icc (-δ) 0) (x : M) (hx : x ∈ U)
      (v : TangentSpace (𝓡 3) x) :
      |(K.flow.connection t).e4 x v v| ≤ (27 * B) * (K.flow.metric t).inner x v v := by
    have h := (K.flow.connection t).bxt x v
    have hv : 0 ≤ (K.flow.metric t).inner x v v := by
      by_cases hv : v = 0
      · subst v; simp
      · exact ((K.flow.metric t).pos x v hv).le
    have hdim : Module.finrank ℝ (TangentSpace (𝓡 3) x) = 3 := finrank_euclideanSpace_fin
    simp only [Fintype.card_fin, hdim] at h
    norm_num at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hbound t ht x hx) (by norm_num)) hv)
  have aEm (x : M) (hx : x ∈ U) (v : TangentSpace (𝓡 3) x) :
      (K.flow.metric (-δ)).cV x v ≤ c * (K.flow.metric 0).cV x v := by
    simpa only [sub_zero, abs_neg, abs_of_nonneg hδ] using
      K.flow.cHS (convex_Icc (-δ) 0) (fun _ ht => ht.2)
        x v (27 * B) (fun t ht => m5 t ht x hx v) hzero aBW
  have hU : IsOpen U := by
    let := (K.flow.metric 0).toMetricSpace
    rw [show U = Metric.ball p r from ((K.flow.metric 0).toMetricSpace_ball p r).symm]
    exact Metric.isOpen_ball
  have hvol := (K.flow.metric 0).ckW
    (K.flow.metric (-δ)) (OpenPartialHomeomorph.refl M) hU (subset_univ U)
    contMDiffOn_id hc (by
      intro x hx v
      change (K.flow.metric (-δ)).cV x (mfderiv (𝓡 3) (𝓡 3) id x v) ≤ _
      rw [mfderiv_id]
      exact aEm x hx v)
    hU.measurableSet (Subset.refl U)
  change (K.flow.metric (-δ)).e6 (id '' U) ≤ _ at hvol
  rw [image_id] at hvol
  rw [auP, auP]
  exact (measure_mono (P.dp9 M K (-δ) 0 (neg_nonpos.mpr hδ) le_rfl p r)).trans hvol
private theorem yFv {B : ℝ} (hB : 0 ≤ B) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ Real.exp (27 * B * δ) ^ 3 ≤ 3 / 2 := by
  have hlog : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  let δ : ℝ := min (1 / 2) (Real.log (3 / 2) / (81 * (B + 1)))
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have ad7 : δ * (81 * (B + 1)) ≤ Real.log (3 / 2) :=
    (le_div_iff₀ (by positivity : 0 < 81 * (B + 1))).mp (min_le_right _ _)
  have cya : 81 * B * δ ≤ Real.log (3 / 2) := by nlinarith
  refine ⟨δ, hδ, hδ1, ?_⟩
  calc
    Real.exp (27 * B * δ) ^ 3 = Real.exp (81 * B * δ) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    _ ≤ Real.exp (Real.log (3 / 2)) := Real.exp_le_exp.mpr cya
    _ = 3 / 2 := Real.exp_log (by norm_num)
namespace cck
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
local instance afn2 (D : d5 3) : ConnectedSpace D.carrier :=
  connectedSpace_iff_univ.mpr D.connected
variable (C : ℕ → d5.{0} 3)
  (K : ∀ k, oz 3 (C k).carrier) (p : ∀ k, (C k).carrier)
theorem yFw
    (P : auG) {B ν : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ k t, t ≤ 0 → ∀ x ∈ ((K k).flow.metric 0).ball (p k) 1,
      |((K k).flow.connection t).iQ x| ≤ B)
    (z9 : ∀ k, m7 ((K k).flow.metric 0)
      (((K k).flow.metric 0).ball (p k) 1) ≤ ENNReal.ofReal ν) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ k,
      m7 ((K k).flow.metric (-δ))
        (((K k).flow.metric (-δ)).ball (p k) 1) ≤ ENNReal.ofReal ((3 / 2) * ν) := by
  obtain ⟨δ, hδ, hδ1, xg⟩ := yFv hB
  refine ⟨δ, hδ, hδ1, fun k => ?_⟩
  have aE3 := yFu P (K k) (p k) hδ.le
    (r := 1) (B := B) (fun t ht x hx => (le_abs_self _).trans (hbound k t ht.2 x hx))
  have ikO : ENNReal.ofReal (Real.exp (27 * B * δ)) ^ 3 ≤ ENNReal.ofReal (3 / 2 : ℝ) := by
    rw [← ENNReal.ofReal_pow (Real.exp_nonneg _)]
    exact ENNReal.ofReal_le_ofReal xg
  apply aE3.trans
  calc
    _ ≤ ENNReal.ofReal (3 / 2 : ℝ) * ENNReal.ofReal ν := mul_le_mul' ikO (z9 k)
    _ = ENNReal.ofReal ((3 / 2) * ν) := (ENNReal.ofReal_mul (by norm_num)).symm
theorem yFx
    (P : auG) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ k t, t ≤ 0 → ∀ x ∈ ((K k).flow.metric 0).ball (p k) 1,
      |((K k).flow.connection t).iQ x| ≤ B)
    (z9 : ∀ k, m7 ((K k).flow.metric 0)
      (((K k).flow.metric 0).ball (p k) 1) =
        ENNReal.ofReal (RiemannianMetric.axf 3 / 2)) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ k,
      m7 ((K k).flow.metric (-δ))
        (((K k).flow.metric (-δ)).ball (p k) 1) ≤
          ENNReal.ofReal ((3 / 4) * RiemannianMetric.axf 3) := by
  obtain ⟨δ, hδ, hδ1, hvol⟩ := yFw
    C K p P hB hbound (fun k => (z9 k).le)
  refine ⟨δ, hδ, hδ1, fun k => ?_⟩
  convert hvol k using 1
  congr 1
  ring
end cck
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT
private theorem yFa
    {X : Type*} [PseudoMetricSpace X]
    (R : X → ℝ) (hR : ∀ y, 0 ≤ R y) (hbounded : BddAbove (range R))
    (p x : X) {r : ℝ} (hr : 0 < r) (hx : x ∈ Metric.ball p r)
    (hRx : 0 < R x) :
    ∃ q : X, ∃ s : ℝ, q ∈ Metric.ball p (2 * r) ∧
      0 < s ∧ s ≤ r ∧ R x ≤ R q ∧
      s * Real.sqrt (R q) = r * Real.sqrt (R x) / 2 ∧
      Metric.ball q s ⊆ Metric.ball p (2 * r) ∧
      ∀ y ∈ Metric.ball q s, R y ≤ 4 * R q := by
  let f : X → ℝ := fun y => Real.sqrt (R y)
  let L : ℝ := r * f x / 2
  have hfx : 0 < f x := Real.sqrt_pos.mpr hRx
  have hL : 0 < L := by dsimp [L]; positivity
  have hbound : BddAbove (f '' (univ : Set X)) := by
    obtain ⟨B, hB⟩ := hbounded
    refine ⟨Real.sqrt B, ?_⟩
    rintro _ ⟨y, _, rfl⟩
    exact Real.sqrt_le_sqrt (hB (mem_range_self y))
  obtain ⟨q, _, _, evy, aby, adh⟩ :=
    Poincare.acI.ioC univ f (dist x)
      (fun _ => 0) hbound hL.le (mem_univ x) hfx
  have hfq : 0 < f q := hfx.trans_le evy
  let s : ℝ := L / f q
  have hs : 0 < s := div_pos hL hfq
  have aed : dist x q + 2 * s ≤ r := by
    have hcancel : 2 * L / f x = r := by
      dsimp [L]
      field_simp
    simpa only [dist_self, zero_add, hcancel, mul_div_assoc] using aby
  have hpx : dist p x < r := by simpa [dist_comm] using Metric.mem_ball.mp hx
  have hq : q ∈ Metric.ball p (2 * r) := by
    rw [Metric.mem_ball, dist_comm]
    linarith [dist_triangle p x q]
  refine ⟨q, s, hq, hs, ?_, ?_, ?_, ?_, ?_⟩
  · linarith [dist_nonneg (x := x) (y := q)]
  · exact (Real.sqrt_le_sqrt_iff (hR q)).mp evy
  · dsimp [s, L]
    rw [div_mul_cancel₀ _ hfq.ne']
  · intro y hy
    have hqy : dist q y < s := by simpa [dist_comm] using Metric.mem_ball.mp hy
    rw [Metric.mem_ball, dist_comm]
    linarith [dist_triangle p x q, dist_triangle p q y]
  · intro y hy
    have hqy : dist q y < s := by simpa [dist_comm] using Metric.mem_ball.mp hy
    have hfy : f y ≤ 2 * f q := adh y (mem_univ y) le_rfl (by
      have htri := dist_triangle x q y
      dsimp [s] at hqy
      linarith)
    have hsq := mul_self_le_mul_self (Real.sqrt_nonneg (R y)) hfy
    dsimp [f] at hsq
    nlinarith [Real.sq_sqrt (hR y), Real.sq_sqrt (hR q)]
variable {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [ConnectedSpace M]
theorem yFb
    (P : auG) (K : oz 3 M)
    (p x : M) {r : ℝ} (hr : 0 < r) (hx : x ∈ (K.flow.metric 0).ball p r) :
    ∃ q : M, ∃ s : ℝ, q ∈ (K.flow.metric 0).ball p (2 * r) ∧
      0 < s ∧ s ≤ r ∧
      (K.flow.connection 0).aF x ≤ (K.flow.connection 0).aF q ∧
      s * Real.sqrt ((K.flow.connection 0).aF q) =
        r * Real.sqrt ((K.flow.connection 0).aF x) / 2 ∧
      (K.flow.metric 0).ball q s ⊆ (K.flow.metric 0).ball p (2 * r) ∧
      (∀ y ∈ (K.flow.metric 0).ball q s,
        (K.flow.connection 0).aF y ≤ 4 * (K.flow.connection 0).aF q) ∧
      ∀ t : ℝ, t ≤ 0 → ∀ y ∈ (K.flow.metric 0).ball q s,
        |(K.flow.connection t).iQ y| ≤
          4 * (K.flow.connection 0).aF q := by
  let g := K.flow.metric 0
  let R := (K.flow.connection 0).aF
  let := g.toMetricSpace
  have hR (y : M) : 0 ≤ R y := (P.ahx M K 0 le_rfl y).le
  have hbounded : BddAbove (range R) := by
    obtain ⟨B, _, hB⟩ := K.a72 0 le_rfl
    refine ⟨3 * B, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact ((K.flow.connection 0).b82 y).trans
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hB y)) (by norm_num))
  obtain ⟨q, s, hq, hs, hsr, hRq, jg, hsubset, adh⟩ :=
    yFa R hR hbounded p x hr
      (by simpa only [g.toMetricSpace_ball] using hx) (P.ahx M K 0 le_rfl x)
  simp only [g.toMetricSpace_ball] at hq hsubset adh
  refine ⟨q, s, hq, hs, hsr, hRq, jg, hsubset, adh, ?_⟩
  intro t ht y hy
  rw [abs_of_nonneg (show 0 ≤ (K.flow.connection t).iQ y from
    Real.sqrt_nonneg _)]
  exact (P.bmQ M K t 0 ht le_rfl y).trans (adh y hy)
end PoincareMT
end
section
open PoincareMT.bfX
open scoped Manifold ContDiff Bundle InnerProductSpace
namespace PoincareMT.aO
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
local instance (x : M) : FiniteDimensional ℝ (TangentSpace (𝓡 3) x) := by
  unfold TangentSpace
  infer_instance
theorem yy8
    (D : aO g) (p : M) (c : ℝ) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∀ (T : (x : M) → aei (TangentSpace (𝓡 3) x) 2)
      (hT : vX (fun x v => T x v))
      (q : aei (TangentSpace (𝓡 3) p) 2 ×
        aei (TangentSpace (𝓡 3) p) 2),
      q ∈ Poincare.acI.bV7 (a1Q c) →
      ⟪q.2, T p - q.1⟫_ℝ = Metric.infDist (T p) (a1Q c) →
      IsLocalMax (fun x => Metric.infDist (T x) (a1Q c)) p →
      ⟪q.2, D.dOl hT p⟫_ℝ ≤ 0 := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro T hT q hq aaD hmax
  obtain ⟨r, Y, hr, hrU, hY, oC, hpar, P, hP, kS⟩ :=
    D.odk p
  exact kS 2 T (fun _ => a1Q c)
    hT (p3t c) (p3u c)
    (p3v c)
    (fun x => mb8 (P x) c) q hq aaD hmax
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.M30
theorem ySI
    {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {a b : ℝ} (hab : a < b) (hC : kD.{u})
    (F : bY n M (Icc a b))
    (yZ : ∀ t ∈ Icc a b, ∀ x, (F.connection t).aaO x)
    (x : M) (v w : TangentSpace (𝓡 n) x)
    (hzero : (F.connection b).jW x v w v w = 0) :
    (F.connection b).agS (F.connection b).wX x ![v, w, v, w] +
      (F.connection b).aMV x v w v w ≤ 0 := by
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hmin : IsMinOn (fun t => (F.connection t).jW x v w v w)
      (Icc a b) b := by
    intro t ht
    change (F.connection b).jW x v w v w ≤ _
    rw [hzero]
    exact (F.connection t).aLF
      x (yZ t ht x) v w
  have hcone : a - b ∈ posTangentConeAt (Icc a b) b :=
    sub_mem_posTangentConeAt_of_segment_subset
      ((convex_Icc a b).segment_subset hb ⟨le_rfl, hab.le⟩)
  have h := hmin.localize.hasFDerivWithinAt_nonneg
    (hC.bSP n M (Icc a b) F b hb x v w v w).hasFDerivWithinAt hcone
  change 0 ≤ (a - b) * (_ + _) at h
  nlinarith
theorem ySH
    {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {a b : ℝ} (hab : a < b) (hC : kD.{u})
    (F : bY n M (Icc a b))
    (yZ : ∀ t ∈ Icc a b, ∀ x, (F.connection t).aaO x)
    (x : M) (v w : TangentSpace (𝓡 n) x)
    (hzero : (F.connection b).jW x v w v w = 0) :
    (F.connection b).aMV x v w v w ≤ 0 := by
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have ab7 := (F.connection b).lWl
    (hC.acO n M (F.metric b) (F.connection b))
    (fun y u z => (F.connection b).aLF
      y (yZ b hb y) u z) x v w hzero
  have aoC := ySI
    hab hC F yZ x v w hzero
  linarith
end PoincareMT.M30
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t2Space d5.t3Space d5.abd
  awl.connectedSpace
namespace aGJ
variable {kappa : ℝ} {source target : awl kappa}
  {J : Set ℝ} {U : Set target.carrier.carrier}
theorem eSy
    (e : aGJ (source := source) (target := target) (J ×ˢ U))
    (hU : IsOpen U) {t : ℝ} (ht : t ∈ J)
    {x : target.carrier.carrier} (hx : x ∈ U) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fun y ↦ (e.toFun (t, y)).2) x := by
  have hs := e.cuy.comp
    (contMDiff_const.prodMk contMDiff_id).contMDiffOn (fun y hy ↦ ⟨ht, hy⟩)
  exact (hs x hx).snd.contMDiffAt (hU.mem_nhds hx)
theorem pew
    (e : aGJ (source := source) (target := target) (J ×ˢ U))
    (hU : IsOpen U) {t : ℝ} (ht : t ∈ J)
    {x : target.carrier.carrier} (hx : x ∈ U) :
    Function.Injective (mfderiv (𝓡 3) (𝓡 3) (fun y ↦ (e.toFun (t, y)).2) x) := by
  let f := fun y ↦ (e.toFun (t, y)).2
  let g := fun y ↦ (e.inverse (t, y)).2
  have hpair (y : target.carrier.carrier) : e.toFun (t, y) = (t, f y) :=
    Prod.ext (e.bv0 t y) rfl
  have hmaps : MapsTo (fun y : source.carrier.carrier ↦ (t, y))
      (f '' U) (e.toFun '' (J ×ˢ U)) := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨(t, y), ⟨ht, hy⟩, hpair y⟩
  have hinv : ContMDiffWithinAt (𝓡 3) (𝓡 3) ∞ g (f '' U) (f x) := by
    have hs := e.cBr.comp
      (contMDiff_const.prodMk contMDiff_id).contMDiffOn hmaps
    exact (hs (f x) (mem_image_of_mem f hx)).snd
  have hleft : EqOn (g ∘ f) id U := by
    intro y hy
    have h := congrArg Prod.snd (e.tA (t, y) ⟨ht, hy⟩)
    simpa only [hpair, Function.comp_apply, id_eq, g] using h
  have hf : MDifferentiableAt (𝓡 3) (𝓡 3) f x :=
    (e.eSy hU ht hx).mdifferentiableAt (by simp)
  have hu := hU.uniqueMDiffWithinAt (I := 𝓡 3) hx
  have hcomp := mfderivWithin_comp x (hinv.mdifferentiableWithinAt (by simp))
    hf.mdifferentiableWithinAt (fun y hy ↦ mem_image_of_mem f hy) hu
  rw [mfderivWithin_congr_of_mem hleft hx, mfderivWithin_id hu,
    mfderivWithin_eq_mfderiv hu hf] at hcomp
  intro v w hvw
  have h := congrArg (mfderivWithin (𝓡 3) (𝓡 3) g (f '' U) (f x)) hvw
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, ← hcomp] at h
  exact h
theorem peo
    (e : aGJ (source := source) (target := target) (J ×ˢ U))
    (hU : IsOpen U) {t : ℝ} (ht : t ∈ J) :
    IsOpen ((fun y ↦ (e.toFun (t, y)).2) '' U) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x, hx, rfl⟩
  have hi := e.pew hU ht hx
  have hfin : Module.finrank ℝ (TangentSpace (𝓡 3) x) =
      Module.finrank ℝ (TangentSpace (𝓡 3) (e.toFun (t, x)).2) := rfl
  let : FiniteDimensional ℝ (TangentSpace (𝓡 3) x) :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.finiteDimensional_of_finite
  let : FiniteDimensional ℝ (TangentSpace (𝓡 3) (e.toFun (t, x)).2) :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.finiteDimensional_of_finite
  have hbij : Function.Bijective
      (mfderiv (𝓡 3) (𝓡 3) (fun y ↦ (e.toFun (t, y)).2) x) :=
    ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hi⟩
  rw [← Poincare.bVy
    (e.eSy hU ht hx) hbij]
  exact image_mem_map (hU.mem_nhds hx)
theorem wgq
    (e : aGJ (source := source) (target := target) (J ×ˢ U))
    (hU : U = univ) (hcompact : IsCompact (univ : Set target.carrier.carrier))
    {t : ℝ} (ht : t ∈ J) :
    Function.Surjective (fun y ↦ (e.toFun (t, y)).2) := by
  let f := fun y ↦ (e.toFun (t, y)).2
  have hopen : IsOpen (range f) := by
    simpa only [hU, image_univ] using e.peo (hU ▸ isOpen_univ) ht
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun x ↦
    (e.eSy (hU ▸ isOpen_univ) ht (hU ▸ mem_univ x)).continuousAt
  have hclosed : IsClosed (range f) := by
    simpa only [image_univ] using (hcompact.image hcont).isClosed
  have kL : range f = univ :=
    (IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨f target.base, mem_range_self target.base⟩)
  exact range_eq_univ.mp kL
end aGJ
namespace aFe
variable {kappa : ℝ} {S : ami kappa}
theorem aoZ (G : aFe S)
    {K : Set G.limit.carrier.carrier} (hK : IsCompact K) :
    ∃ j, K ⊆ G.exhaustion j := by
  have hmono : Monotone G.exhaustion := monotone_nat_of_le_succ G.aM9
  exact hK.elim_directed_cover G.exhaustion G.ae9
    (by rw [G.aR6]; exact subset_univ _) hmono.directed_le
theorem jLc (G : aFe S)
    (hcompact : IsCompact (univ : Set G.limit.carrier.carrier)) :
    ∀ᶠ k in atTop, G.exhaustion k = univ := by
  have hmono : Monotone G.exhaustion := monotone_nat_of_le_succ G.aM9
  obtain ⟨j, hj⟩ := G.aoZ hcompact
  filter_upwards [eventually_ge_atTop j] with k hk
  exact univ_subset_iff.mp (hj.trans (hmono hk))
end aFe
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle Topology ENNReal unitInterval
universe u
namespace PoincareMT
def oMJ (S : aPQ.{u}) : Prop :=
  ∀ {A : l5.{u}} (C : aAY A)
    (aRI : Subsingleton
      (HomotopyGroup.Pi 2 C.carrier.carrier C.basepoint))
    (xi : HomotopyGroup.Pi 3 C.carrier.carrier C.basepoint),
    Nonempty (icM C S.quotient.map
      (S.core C.compact C.connected C.basepoint aRI).boE xi)
def oMK (S : aPQ.{u}) : Prop :=
  ∀ {M : Type u} [TopologicalSpace M]
    [ChartedSpace lQ M] [IsManifold (𝓡 3) ∞ M]
    [T2Space M] [SecondCountableTopology M]
    (g : RiemannianMetric 3 M)
    (compact : IsCompact (Set.univ : Set M))
    (connected : IsConnected (Set.univ : Set M))
    (x : M) (aRI : Subsingleton (HomotopyGroup.Pi 2 M x)),
    let e := (S.core compact connected x aRI).boE
    ∃ zeta : ℝ, 0 < zeta ∧
      ∀ (xi : HomotopyGroup.Pi 3 M x) (Gamma : beX (M := M)),
        bCF Gamma = ⟨x, e.symm xi⟩ →
        (∀ c : abk, ayZ g (Gamma.family c) < zeta) →
        xi = 1
def eOq : Prop :=
  ∃ S : aPQ.{u},
    oMJ S ∧
      oMK S ∧
      Nonempty aGH.{u}
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
def dBo (F : kW.{u}) (J : Set ℝ) : Prop :=
  ∀ t ∈ J, t ∈ F.lG →
    F.parameters.delta t < bST F.aj5 ∧
      F.parameters.h t < bSU F.aj5
def esu (F : kW.{u}) (J : Set ℝ) : Prop :=
  ∀ t ∈ J, t ∈ F.vO → ∀ x : (F.slice t).carrier,
    -6 / (1 + 4 * t) ≤ (F.connection t).aF x
def bIH {M N : Type u}
    [TopologicalSpace M] [ChartedSpace lQ M]
    [IsManifold (𝓡 3) ∞ M]
    [TopologicalSpace N] [ChartedSpace lQ N]
    [IsManifold (𝓡 3) ∞ N]
    (B : aGH)
    (x : M) (y : N)
    (f : ContinuousMap M N)
    (alpha : HomotopyGroup.Pi 2 (yW (M := M))
      (aky x))
    (beta : HomotopyGroup.Pi 2 (yW (M := N))
      (aky y)) : Prop :=
  ∃ L : bto f,
    ∃ p : Path (f x) y,
      ∃ lp : fNb p,
        bfF.map (B.transport 2) lp.loop
          (aBg (n := 2) L.map
            (L.caT (rfl : f x = f x)) alpha) = beta
structure b05 (q : aGf)
    {A : l5.{u}}
    (C : aAY A) where
  a8A : RiemannianMetric 3 A.carrier
  metric : RiemannianMetric 3 C.carrier.carrier
  connection : aO metric
  amg : ∀ x v w,
    a8A.inner (C.inclusion x)
      (mfderiv (𝓡 3) (𝓡 3) C.inclusion x v)
      (mfderiv (𝓡 3) (𝓡 3) C.inclusion x w) = metric.inner x v w
  family : ContinuousMap abk
    (yW (M := C.carrier.carrier))
  cQd : a0w family
  alpha : HomotopyGroup.Pi 2 (yW (M := C.carrier.carrier))
    (aky C.basepoint)
  represents : bLY q C.basepoint alpha family
  aRI : Subsingleton
    (HomotopyGroup.Pi 2 C.carrier.carrier C.basepoint)
  cH2 : HomotopyGroup.Pi 2
      (yW (M := C.carrier.carrier))
      (aky C.basepoint) ≃*
        HomotopyGroup.Pi 3 C.carrier.carrier C.basepoint
  jzU : cH2 alpha ≠ 1
structure jzS (events : Set ℝ) (a b : ℝ) where
  count : ℕ
  time : Fin count → ℝ
  strict_mono : StrictMono time
  u0T : ∀ i, time i ∈ Set.Ioo a b
  complete : Set.range time = events ∩ Set.Ioo a b
structure gw3
    {g₀ : k5}
    {D : ayb.{u} g₀}
    {W : aFb D.flow}
    {T : ℝ} {P : aMw D.flow T W}
    {K : aO9 D}
    {C : aRf D K}
    {H : aUv D W P K C}
    (B : aGH)
    (A : baw D W P K C H B)
    (q : aGf)
    (S : Set.Icc (0 : ℝ) T)
    (s : Set.Icc (0 : ℝ) T)
    (hS : S.1 ∈ D.flow.lG)
    (hpost : Nonempty (D.flow.slice S.1).carrier)
    (hdelta : D.flow.parameters.delta S.1 <
      bST D.flow.aj5)
    (hh : D.flow.parameters.h S.1 <
      bSU D.flow.aj5)
    (eta : ℝ) (jh : 0 < eta) where
  pre : b05 q (P.component s)
  post : b05 q (H.aEw S hS hpost).child
  oMq : (D.flow.event S.1 hS).kQ < s.1
  oMr : Disjoint D.flow.lG
    (Set.Ioc (D.flow.event S.1 hS).kQ s.1)
  jzV : Diffeomorph (𝓡 3) (𝓡 3)
    (P.component ⟨(D.flow.event S.1 hS).kQ,
      ⟨(D.flow.event S.1 hS).ayz,
        (D.flow.event S.1 hS).ag9.le.trans S.2.2⟩⟩).carrier.carrier
    (H.aEw S hS hpost).parent.carrier.carrier ∞
  u0U : ∀ x,
    (H.aEw S hS hpost).parent.inclusion
      (jzV x) =
      (P.component ⟨(D.flow.event S.1 hS).kQ,
        ⟨(D.flow.event S.1 hS).ayz,
          (D.flow.event S.1 hS).ag9.le.trans S.2.2⟩⟩).inclusion x
  u0V :
    Path
      (jzV
        (P.component ⟨(D.flow.event S.1 hS).kQ,
          ⟨(D.flow.event S.1 hS).ayz,
            (D.flow.event S.1 hS).ag9.le.trans S.2.2⟩⟩).basepoint)
      (H.aEw S hS hpost).parent.basepoint
  gw4 : Diffeomorph (𝓡 3) (𝓡 3)
    (P.component s).carrier.carrier
    (H.aEw S hS hpost).parent.carrier.carrier ∞
  u0W : ∀ x,
    gw4 x = jzV
      ((P.bhi
        ⟨(D.flow.event S.1 hS).kQ,
          ⟨(D.flow.event S.1 hS).ayz,
            (D.flow.event S.1 hS).ag9.le.trans S.2.2⟩⟩
        s oMq oMr).symm x)
  bhk_eq_parent : ∀ x v w,
    ((H.aEw S hS hpost).cAu s.1).inner
      (gw4 x)
      (mfderiv (𝓡 3) (𝓡 3) gw4 x v)
      (mfderiv (𝓡 3) (𝓡 3) gw4 x w) =
      pre.metric.inner x v w
  f : ContinuousMap
    (P.component s).carrier.carrier
    (H.aEw S hS hpost).child.carrier.carrier
  smooth : ContMDiff (𝓡 3) (𝓡 3) ∞ f
  oMs : Path (f (P.component s).basepoint)
    (H.aEw S hS hpost).child.basepoint
  jzT : fNb oMs
  loop : bto f
  oMt :
    bfF.map (B.transport 2) jzT.loop
      (aBg (n := 2) loop.map
        (loop.caT (rfl : f (P.component s).basepoint =
          f (P.component s).basepoint)) pre.alpha) = post.alpha
  ljZ : ∀ γ, a9Q γ →
    a9Q (loop.map γ)
  u0Y :
    ContinuousMap.Homotopic f
      ((A.cH3 S hS hpost hdelta hh).comparison.map.comp
        (bAt gw4))
  u0Z : post.metric =
    (H.aEw S hS hpost).bSW
  jzW : ∀ x y,
    post.metric.edist (f x) (f y) ≤
      ENNReal.ofReal (1 + eta) * pre.metric.edist x y
  oMu : ∀ γ (Dγ : aok pre.metric γ),
    ∃ Eγ : aok post.metric (loop.map γ),
      Eγ.area ≤ (1 + eta) ^ 2 * Dγ.area
  oMv : ∀ F : ContinuousMap abk
      (yW (M := (P.component s).carrier.carrier)),
    a0w F →
    bLY q (P.component s).basepoint pre.alpha F →
      bLY q (H.aEw S hS hpost).child.basepoint post.alpha
        (loop.map.comp F)
structure gw1
    {g₀ : k5}
    {D : ayb.{u} g₀}
    {W : aFb D.flow}
    {T : ℝ} {P : aMw D.flow T W}
    {K : aO9 D}
    {C : aRf D K}
    {H : aUv D W P K C}
    (B : aGH)
    (A : baw D W P K C H B)
    (q : aGf)
    (S : Set.Icc (0 : ℝ) T)
    (hS : S.1 ∈ D.flow.lG)
    (hpost : Nonempty (D.flow.slice S.1).carrier)
    (hdelta : D.flow.parameters.delta S.1 <
      bST D.flow.aj5)
    (hh : D.flow.parameters.h S.1 <
      bSU D.flow.aj5)
    (eta : ℝ) (jh : 0 < eta) where
  delta : ℝ
  avI : 0 < delta
  transport : ∀ s : Set.Icc (0 : ℝ) T,
    S.1 - delta < s.1 → s.1 < S.1 →
    (D.flow.event S.1 hS).kQ < s.1 →
    Disjoint D.flow.lG
      (Set.Ioc (D.flow.event S.1 hS).kQ s.1) →
    gw3 B A q S s hS hpost hdelta hh eta jh
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle Topology ENNReal intervalIntegral
universe u
namespace PoincareMT
variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace lQ M] [IsManifold (𝓡 3) ∞ M]
private theorem u0u (g : RiemannianMetric 3 M)
    (c : yW (M := M)) : 0 ≤ als g c := by
  apply Real.sInf_nonneg
  rintro a ⟨D, rfl⟩
  exact D.bKV
private theorem u0v {a b : ℝ} (F : bY 3 M (Set.Icc a b))
    (w d t : ℝ) :
    aVD F (w + d) t = aVD F w t +
      Real.exp (-(∫ s in a..t, aSJ F s / 2)) * d := by
  unfold aVD aSJ
  ring
private theorem u0w {a b : ℝ} (F : bY 3 M (Set.Icc a b))
    {w v : ℝ} (h : w ≤ v) (t : ℝ) :
    aVD F w t ≤ aVD F v t := by
  unfold aVD
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right h _) (Real.exp_pos _).le
theorem oMd
    (ag7 : aVC.{u})
    (aPI : bR3.{u})
    {aoN : aLi.{u}}
    (ari : a1z ag7 aoN)
    {a b : ℝ} (P : bLt M a b)
    (hconnected : IsConnected (Set.univ : Set M)) (basepoint : M)
    (hpi : Subsingleton (HomotopyGroup.Pi 2 M basepoint))
    (hnontrivial : ¬ P.family.Homotopic (dxp basepoint))
    (e eta : ℝ) (he : 0 < e) (jh : 0 < eta) :
    let A := aVD P.flow
      (b04 (P.flow.metric a) P.family) b
    let E := Real.exp (-(∫ s in a..b, aSJ P.flow s / 2))
    0 ≤ A + (2 * E + 1) * e ∧
      b04 (P.flow.metric b) P.family ≤
        max eta (A + (2 * E + 1) * e) := by
  classical
  let : T2Space M := P.hausdorff
  let : SecondCountableTopology M := P.eK6
  dsimp only
  let A := aVD P.flow
    (b04 (P.flow.metric a) P.family) b
  let E := Real.exp (-(∫ s in a..b, aSJ P.flow s / 2))
  have hE : 0 < E := Real.exp_pos _
  obtain ⟨G, hGn, hGh, hG⟩ :=
    (ag7.ff5 (P.flow.metric a) P.compact P.family P.cQd).e9E e he
  obtain ⟨r, hr, tO⟩ := aPI.d3k.jgs
    (P.flow.metric b) P.compact hconnected basepoint hpi
  obtain ⟨q, hq, _, cQ⟩ :=
    aPI.d3k.gl4 (P.flow.metric b) P.compact eta jh
  let z := min e (min r q)
  have hz : 0 < z := lt_min he (lt_min hr hq)
  have hze : z ≤ e := min_le_left _ _
  have hzr : z ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have hzq : z ≤ q := (min_le_right _ _).trans (min_le_right _ _)
  let Q : bLt M a b := { P with family := G, cQd := hGn }
  obtain ⟨K⟩ := ari M Q
  obtain ⟨D⟩ := K.deformation z hz
  let ta : Set.Icc a b := ⟨a, le_rfl, P.cPM⟩
  let tb : Set.Icc a b := ⟨b, P.cPM, le_rfl⟩
  have hhom : P.family.Homotopic (D.family tb) :=
    hGh.trans (D.k14 tb)
  have hpoint : ∀ c, aVD P.flow
      (als (P.flow.metric a) (D.family ta c)) b + z ≤
      A + (2 * E + 1) * e := by
    intro c
    have oC := (abs_lt.mp (D.k15 c)).2
    have hsup : als (P.flow.metric a) (G c) ≤
        bCs (P.flow.metric a) G :=
      le_csSup (ag7.family (P.flow.metric a) P.compact G hGn).h5g
        (Set.mem_range_self c)
    have hc : als (P.flow.metric a) (D.family ta c) ≤
        b04 (P.flow.metric a) P.family + (e + z) := by
      change als (P.flow.metric a) (D.family ta c) -
        als (P.flow.metric a) (G c) < z at oC
      linarith
    have hp := u0w P.flow hc b
    rw [u0v] at hp
    change aVD P.flow
      (als (P.flow.metric a) (D.family ta c)) b ≤ A + E * (e + z) at hp
    nlinarith
  have atN : ∃ c, ¬ ayZ (P.flow.metric b) (D.family tb c) < z := by
    by_contra! hall
    exact hnontrivial (hhom.trans
      (tO (D.family tb) (D.null tb) (fun c => (hall c).trans_le hzr)))
  obtain ⟨c, hc⟩ := atN
  have hbound := (D.jrI c).resolve_left hc
  have hnonneg : 0 ≤ A + (2 * E + 1) * e :=
    (u0u (P.flow.metric b) (D.family tb c)).trans
      (hbound.trans (hpoint c))
  refine ⟨hnonneg, ?_⟩
  apply (ag7.ff5 (P.flow.metric b) P.compact P.family P.cQd).jzJ
    (D.family tb) (D.null tb) hhom |>.trans
  obtain ⟨c, hc⟩ := (ag7.family (P.flow.metric b) P.compact
    (D.family tb) (D.null tb)).attained
  rw [← hc]
  rcases D.jrI c with hs | hl
  · obtain ⟨disk, aj9⟩ := cQ (D.family tb c) (hs.trans_le hzq)
    exact ((dMF _ _ disk).trans aj9.le).trans (le_max_left _ _)
  · exact (hl.trans (hpoint c)).trans (le_max_right _ _)
theorem u0t
    (ag7 : aVC.{u})
    (aPI : bR3.{u})
    {aoN : aLi.{u}}
    (ari : a1z ag7 aoN)
    {a b : ℝ} (P : bLt M a b)
    (hconnected : IsConnected (Set.univ : Set M)) (basepoint : M)
    (hpi : Subsingleton (HomotopyGroup.Pi 2 M basepoint))
    (hnontrivial : ¬ P.family.Homotopic (dxp basepoint)) :
    b04 (P.flow.metric b) P.family ≤
      aVD P.flow
        (b04 (P.flow.metric a) P.family) b := by
  let A := aVD P.flow
    (b04 (P.flow.metric a) P.family) b
  let E := Real.exp (-(∫ s in a..b, aSJ P.flow s / 2))
  have hE : 0 < 2 * E + 1 := by dsimp [E]; positivity
  have hA : 0 ≤ A := by
    by_contra! hneg
    have h := (oMd ag7 aPI ari P hconnected basepoint hpi hnontrivial
      (-A / (2 * (2 * E + 1))) 1
      (div_pos (neg_pos.mpr hneg) (mul_pos (by norm_num) hE)) zero_lt_one).1
    change 0 ≤ A + (2 * E + 1) * (-A / (2 * (2 * E + 1))) at h
    field_simp at h
    nlinarith
  apply le_of_forall_pos_le_add
  intro eps oQ
  have h := (oMd ag7 aPI ari P hconnected basepoint hpi hnontrivial
    (eps / (2 * E + 1)) eps (div_pos oQ hE) oQ).2
  change _ ≤ max eps (A + (2 * E + 1) * (eps / (2 * E + 1))) at h
  have heq : (2 * E + 1) * (eps / (2 * E + 1)) = eps :=
    mul_div_cancel₀ _ (ne_of_gt hE)
  rw [heq] at h
  exact h.trans (max_le (by linarith) le_rfl)
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContMDiff ContDiff Bundle Topology intervalIntegral BigOperators
universe u
namespace PoincareMT
variable {n : ℕ} {X : Type u} [TopologicalSpace X] {time : X → ℝ}
  {I : mO}
structure o08
    (G : wN n X time I)
    (Q : ℝ) (hQ : 0 < Q) (a : ℝ)
    (G' : wN n X
      (fun x => afw Q a (time x)) (alD Q hQ a I)) where
  lxc : G'.e9.chartedSpace = G.e9.chartedSpace
  bAG : Diffeomorph (gI n) (gI n) G.Point G'.Point ∞
  vHw : ∀ p, bAG p = p
  vHx : ∀ p (Z : TangentSpace (gI n) p),
    (show ahC n from
      mfderiv (gI n) (gI n) bAG p Z) = Z
  vHy : ∀ p,
    G'.e9.rW (bAG p) =
      afw Q a (G.e9.rW p)
  ajt_map : ∀ p,
    mfderiv (gI n) (gI n) bAG p
      (G.e9.ajt p) = Q • G'.e9.ajt (bAG p)
  gAy : ∀ p, G.Horizontal p ≃L[ℝ] G'.Horizontal (bAG p)
  vHA : ∀ p (v : G.Horizontal p),
    (gAy p v).val =
      mfderiv (gI n) (gI n) bAG p v.val
  lxd : ∀ p v w,
    G'.e9.q8.inner (bAG p)
      (gAy p v) (gAy p w) =
      Q * G.e9.q8.inner p v w
  vHB : ∀ p,
    afA G'.wC (bAG p) =
      Q⁻¹ * afA G.wC p
  ijD : ∀ t,
    Diffeomorph (𝓡 n) (𝓡 n) (G.slices t).Point
      (G'.slices (afw Q a t)).Point ∞
  vHC : ∀ t x,
    (ijD t x).val = bAG x.val
  jGl : ∀ t (x : (G.slices t).Point) (v : TangentSpace (𝓡 n) x),
    (show ahC n from
      ((G'.slices (afw Q a t)).aoE (ijD t x)
        (mfderiv (𝓡 n) (𝓡 n) (ijD t) x v)).val) =
      (gAy x.val ((G.slices t).aoE x v)).val
  ijE : ∀ t,
    ame (G.slices t).abN
      (G'.slices (afw Q a t)).abN (ijD t) Q
  eQ2 : ∀ x : G.Point,
    G.Horizontal x ≃L[ℝ] G'.Horizontal (bAG x)
  vHD : ∀ x v,
    eQ2 x v = (Real.sqrt Q)⁻¹ • gAy x v
  vHE : ∀ x v w,
    G'.e9.q8.inner (bAG x)
      (eQ2 x v) (eQ2 x w) =
      G.e9.q8.inner x v w
  bqN : ∀ (T τ₁ τ₂ : ℝ) (x y : G.Point),
    zH G T τ₁ τ₂ x y →
    zH G' (afw Q a T) (Q * τ₁) (Q * τ₂)
      (bAG x) (bAG y)
  vHF : ∀ T τ₁ τ₂ x y p s,
    (bqN T τ₁ τ₂ x y p).curve (Q * s) = bAG (p.curve s)
  vHG : ∀ T τ₁ τ₂ x y p,
    ag5 G' (bqN T τ₁ τ₂ x y p) =
      Real.sqrt Q * ag5 G p
  vHH : ∀ T τ₁ τ₂ x y
    (p' : zH G' (afw Q a T) (Q * τ₁) (Q * τ₂)
      (bAG x) (bAG y)),
    ∃ p : zH G T τ₁ τ₂ x y,
      ∀ s, p'.curve (Q * s) = bAG (p.curve s)
  vHI : ∀ T τ₁ τ₂ x y
    (p' : zH G' (afw Q a T) (Q * τ₁) (Q * τ₂)
      (bAG x) (bAG y)),
    ∃ p : zH G T τ₁ τ₂ x y,
      bqN T τ₁ τ₂ x y p = p'
  vHJ : ∀ T τ₁ τ₂ x y
    (p : zH G T τ₁ τ₂ x y),
    ajV (bqN T τ₁ τ₂ x y p) ↔ ajV p
  vHK : ∀ T τ₁ τ₂ x y
    (p' : zH G' (afw Q a T) (Q * τ₁) (Q * τ₂)
      (bAG x) (bAG y)),
    ∃ p : zH G T τ₁ τ₂ x y,
      bqN T τ₁ τ₂ x y p = p' ∧
      ag5 G' p' =
        Real.sqrt Q * ag5 G p
  vHL : ∀ T τ₁ τ₂ x y,
    0 < τ₂ → btD G T τ₁ τ₂ x y →
    aQx G' (afw Q a T) (Q * τ₁) (Q * τ₂)
        (bAG x) (bAG y) =
      aQx G T τ₁ τ₂ x y
  density : ∀ (_T _τ : ℝ) (_x _q : G.Point), ℝ
  gxo : ∀ T τ x q,
    0 < τ → G.e9.rW x = T →
    G.e9.rW q = T - τ → btD G T 0 τ x q →
    density T τ x q = Real.rpow τ (-(n : ℝ) / 2) *
      Real.exp (-aQx G T 0 τ x q)
  density' : ∀ (_T _τ : ℝ) (_x _q : G'.Point), ℝ
  vHM : ∀ T τ x q,
    0 < τ → G'.e9.rW x = T →
    G'.e9.rW q = T - τ → btD G' T 0 τ x q →
    density' T τ x q = Real.rpow τ (-(n : ℝ) / 2) *
      Real.exp (-aQx G' T 0 τ x q)
  vHN : ∀ T τ x q,
    0 < τ → G.e9.rW x = T →
    G.e9.rW q = T - τ → btD G T 0 τ x q →
    density' (afw Q a T) (Q * τ) (bAG x) (bAG q) =
      Real.rpow Q (-(n : ℝ) / 2) * density T τ x q
  gAz : ∀ (T : ℝ) (x : G.Point) (_E : acB G T x),
    acB G' (afw Q a T) (bAG x)
  vHO : ∀ T x (E : acB G T x) Z s,
    (Z, s) ∈ E.domain ↔
      (eQ2 x Z, Real.sqrt Q * s) ∈ (gAz T x E).domain
  vHP : ∀ T x (E : acB G T x) Z s,
    (Z, s) ∈ E.domain →
      (gAz T x E).gamma (eQ2 x Z) (Real.sqrt Q * s) =
        bAG (E.gamma Z s)
  vHQ : ∀ (T τ : ℝ) (x : G.Point)
    (E : acB G T x)
    (H : alT G T τ x E),
      ∃ H' : alT G' (afw Q a T) (Q * τ)
          (bAG x) (gAz T x E),
        (∀ Z, Z ∈ H.carrier ↔ eQ2 x Z ∈ H'.carrier) ∧
        ∃ D : cmE G T τ x E H,
          ∃ D' : cmE G' (afw Q a T) (Q * τ)
              (bAG x) (gAz T x E) H',
            (∀ Z, Z ∈ H.carrier →
              D'.jacobian (eQ2 x Z) =
                Real.rpow Q ((n : ℝ) / 2) * D.jacobian Z) ∧
            (fun q => bAG q.val) ''
                (H.ahe '' H.carrier) =
              (fun q => q.val) '' (H'.ahe '' H'.carrier) ∧
            (∫ q in H.ahe '' H.carrier,
                density T τ x q.val ∂m7
                  (G.slices (T - τ)).abN) =
              ∫ q' in H'.ahe '' H'.carrier,
                density' (afw Q a T) (Q * τ) (bAG x) q'.val
                  ∂m7
                    (G'.slices (afw Q a T - Q * τ)).abN
  vHS : ∀ (T : ℝ) (x : G.Point)
    (E : acB G T x) Z s,
    (Z, s) ∈ aFx G E ↔
      (eQ2 x Z, Real.sqrt Q * s) ∈
        aFx G' (gAz T x E)
  vHU : ∀ (T τ : ℝ) (x : G.Point)
    (E : acB G T x)
    (H : alT G T τ x E),
    Nonempty (cmE G T τ x E H)
def oXv
    (G : wN n X time I) : Prop :=
  ∀ (Q : ℝ) (hQ : 0 < Q) (a : ℝ),
    ∃ G' : wN n X
      (fun x => afw Q a (time x)) (alD Q hQ a I),
      Nonempty (o08 G Q hQ a G')
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.asF
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T3Space M] [ConnectedSpace M] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M]
  {I : mO} (F : bY n M I.domain)
  (P : asF F.metric I)
noncomputable def idb
    (h : a0G P.aIM)
    (T iE : ℝ) (hT : T ∈ I.domain) :
    ctB (P.toacL h) M I
      P.product.amx P.product.aGg F T iE where
  ahN := by
    intro t _
    exact congrFun P.product.dQ4.symm t
  point_map := P.aaF
  cIc := P.ihU
  ido := P.oXB.continuousOn
  bqN := fun _ _ _ _ p _ => P.ltE F h hT p
  esP := by
    intro τ₁ τ₂ x y p _
    change P.aaF (p.curve τ₁) = P.aaF x
    rw [p.aTy]
  dRb := by
    intro τ₁ τ₂ x y p _
    change P.aaF (p.curve τ₂) = P.aaF y
    rw [p.aQy]
  fgp := fun _ _ _ _ _ _ _ _ => rfl
  gxr := by
    intro τ₁ τ₂ x y p _ s hs
    exact P.vwX (p.curve s) (T - s)
      ((P.ltE F h hT p).agF s hs) (p.ay6 s hs)
  idp := by
    intro τ₁ τ₂ q
    refine ⟨P.vwo F q h, ?_⟩
    intro s hs
    change P.product.amx.tol9 (⟨T - s, q.agF s hs⟩, q.curve s) =
      P.aSI F q s
    unfold aSI
    congr 1
    apply Prod.ext
    · apply Subtype.ext
      exact ((P.product.oZ.interval I).cgb (q.agF s hs)).symm
    · rfl
  eOW := fun _ _ _ _ _ _ p s _ => P.lkL h p s
@[simp] theorem ae3O
    (h : a0G P.aIM)
    (T iE : ℝ) (hT : T ∈ I.domain) :
    (P.idb F h T iE hT).point_map = P.aaF := rfl
end PoincareMT.asF
end
section
set_option backward.isDefEq.respectTransparency true
set_option autoImplicit true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
namespace PoincareMT.M13
export PoincareMT.aNR
  (lvs fQo fQC bI2 eul dCB gAv ijy gAw aLp aB1 jGi ijz gAx ijA lw8 bMf dCC fQD lw9 lxa)
export PoincareMT.Homothety (ado bHZ)
end PoincareMT.M13
end
section
set_option maxHeartbeats 800000
open scoped Manifold ContDiff Bundle BigOperators Topology
universe u
namespace Poincare.bY.ad8
open PoincareMT
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {J : Set ℝ}
private lemma pmt
    (F : bY n M J) {k : ℕ}
    {T : ℝ → r6 n M (k + 2)}
    {t : ℝ} (ht : t ∈ interior J) (x : M)
    (hT : ∀ s, vX (T s))
    (hd : ∀ z, DifferentiableAt ℝ (fun s => T s x z) t)
    (v : Fin k → TangentSpace (𝓡 n) x) :
    DifferentiableAt ℝ (fun s => (F.metric s).ak7 (T s) x v) t := by
  exact (F.dQH
    (W := fun _ y z => deriv (fun s => T s y z) t) ht x hT
    (fun z => (hd z).hasDerivAt) v).differentiableAt
lemma wAu
    (hC : ai0.{u}) (F : bY n M J)
    {t : ℝ} (ht : t ∈ interior J) (x : M)
    (v : Fin 2 → TangentSpace (𝓡 n) x) :
    DifferentiableAt ℝ (fun s =>
      ∑ i, ∑ j, (F.connection s).jW x (v 0)
        ((F.metric s).orthonormalBasis x i) (v 1) ((F.metric s).orthonormalBasis x j) *
        (F.connection s).e4 x ((F.metric s).orthonormalBasis x i)
          ((F.metric s).orthonormalBasis x j)) t := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective ![4, 0, 5, 2, 1, 3] (by decide)
  let S : ℝ → r6 n M 6 := fun s y z =>
    tensorProduct (F.connection s).wX (F.connection s).v9
      y (z ∘ σ)
  have hS (s : ℝ) : vX (S s) :=
    (bHX
      (hC.acO n M (F.metric s) (F.connection s)).1
      (hC.acO n M (F.metric s) (F.connection s)).2.1).perm σ
  have hd (z : Fin 6 → TangentSpace (𝓡 n) x) :
      DifferentiableAt ℝ (fun s => S s x z) t := by
    exact ((hC.bSP n M J F t (interior_subset ht) x
      (z (σ 0)) (z (σ 1)) (z (σ 2)) (z (σ 3))).hasDerivAt
        (mem_interior_iff_mem_nhds.mp ht)).differentiableAt.mul
      ((hC.e4_evolution n M J F t (interior_subset ht) x
        (z (σ 4)) (z (σ 5))).hasDerivAt
          (mem_interior_iff_mem_nhds.mp ht)).differentiableAt
  have h := pmt F ht x
    (fun s => (hS s).ak7 (g := F.metric s))
    (fun z => pmt F ht x hS hd z) v
  simpa only [S, σ, ← aO.lJx] using h
lemma wAv
    (hC : ai0.{u}) (F : bY n M J)
    (T₀ : ℝ) {t : ℝ} (ht : t ∈ interior J) (hτ : t - T₀ ≠ 0)
    (x : M) (a b : TangentSpace (𝓡 n) x) :
    let P : ℝ → r6 n M 3 := fun s y z =>
      akR (F.connection s) y (z 0) (z 1) (z 2)
    let C : ℝ → r6 n M 2 := fun s y z =>
      ∑ i, ∑ j, (F.connection s).jW y (z 0)
        ((F.metric s).orthonormalBasis y i) (z 1) ((F.metric s).orthonormalBasis y j) *
        (F.connection s).e4 y ((F.metric s).orthonormalBasis y i)
          ((F.metric s).orthonormalBasis y j)
    F.aIL (fun s y z => aLs (F.connection s) (s - T₀) y
        (z 0) (z 1)) t x ![a, b] =
      F.aIL (fun s => (F.metric s).ak7
        ((F.connection s).j7 (P s))) t x ![a, b] +
      F.aIL C t x ![a, b] +
      F.aIL (fun s y z =>
        (F.connection s).v9 y z / (2 * (s - T₀))) t x ![a, b] := by
  let P : ℝ → r6 n M 3 := fun s y z =>
    akR (F.connection s) y (z 0) (z 1) (z 2)
  let B : ℝ → r6 n M 2 := fun s =>
    (F.metric s).ak7 ((F.connection s).j7 (P s))
  let C : ℝ → r6 n M 2 := fun s y z =>
    ∑ i, ∑ j, (F.connection s).jW y (z 0)
      ((F.metric s).orthonormalBasis y i) (z 1) ((F.metric s).orthonormalBasis y j) *
      (F.connection s).e4 y ((F.metric s).orthonormalBasis y i)
        ((F.metric s).orthonormalBasis y j)
  let Q : ℝ → r6 n M 2 := fun s y z =>
    (F.connection s).v9 y z / (2 * (s - T₀))
  have hD (s) := hC.acO n M (F.metric s) (F.connection s)
  have hB : vX (B t) :=
    ((hD t).2.2.1 _ _ (dDD _ (hD t))).ak7
  have hCs : vX (C t) :=
    (F.connection t).jMS (hD t)
  have hQ : vX (Q t) := by
    simpa only [Q, div_eq_mul_inv, mul_comm] using
      (hD t).2.1.const_mul (2 * (t - T₀))⁻¹
  have hdB : DifferentiableAt ℝ (fun s => B s x ![a, b]) t :=
    (wAw hC F ht x a b).differentiableAt
  have hdC : DifferentiableAt ℝ (fun s => C s x ![a, b]) t :=
    wAu hC F ht x ![a, b]
  have hdQ : DifferentiableAt ℝ (fun s => Q s x ![a, b]) t :=
    ((hC.e4_evolution n M J F t (interior_subset ht) x a b).hasDerivAt
      (mem_interior_iff_mem_nhds.mp ht)).differentiableAt.div
        (differentiableAt_const _ |>.mul (differentiableAt_id.sub_const T₀))
        (mul_ne_zero (by norm_num) hτ)
  have heq : (fun s y z => aLs (F.connection s) (s - T₀) y (z 0) (z 1)) =
      (fun s y z => (B s y z + C s y z) + Q s y z) := by
    funext s y z
    have hz : z = ![z 0, z 1] := by ext i; fin_cases i <;> rfl
    rw [hz]
    rw [jMR _ (hD s)]
    dsimp only [B, C, Q, P, RiemannianMetric.ak7]
    apply congrArg (fun r : ℝ => _ + r + _)
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have hs := (hD s).2.2.2.1
    rw [(hs y _ _ _ _).2.1, (hs y _ _ _ _).1,
      (hs y _ _ _ _).2.1, (hs y _ _ _ _).1, neg_neg]
  rw [heq, F.pmu (hB.add hCs) hQ
    ((hD t).2.2.1 _ _ (hB.add hCs)) ((hD t).2.2.1 _ _ hQ)
    x ![a, b] (hdB.add hdC) hdQ,
    F.pmu hB hCs ((hD t).2.2.1 _ _ hB)
      ((hD t).2.2.1 _ _ hCs) x ![a, b] hdB hdC]
lemma wAx
    {g : RiemannianMetric n M} (D : aO g)
    (hD : D.adt) (τ : ℝ)
    (x : M) (a b : TangentSpace (𝓡 n) x) :
    let e := g.orthonormalBasis x
    let P : r6 n M 3 := fun y z =>
      akR D y (z 0) (z 1) (z 2)
    (∑ i, ∑ j, D.jW x a (e i) b (e j) *
      aLs D τ x (e i) (e j)) =
      (∑ k, ∑ i, ∑ j, D.jW x a (e i) b (e j) *
        D.j7 P x ![e k, e k, e i, e j]) +
      (∑ i, ∑ j, ∑ k, ∑ l, D.jW x a (e i) b (e j) *
        D.jW x (e i) (e k) (e j) (e l) * D.e4 x (e k) (e l)) +
      (∑ i, ∑ j, D.jW x a (e i) b (e j) *
        (D.e4 x (e i) (e j) / (2 * τ))) := by
  dsimp only
  have aFt (i j k l) :
      D.jW x (g.orthonormalBasis x k) (g.orthonormalBasis x i)
        (g.orthonormalBasis x l) (g.orthonormalBasis x j) =
      D.jW x (g.orthonormalBasis x i) (g.orthonormalBasis x k)
        (g.orthonormalBasis x j) (g.orthonormalBasis x l) := by
    have hs := hD.2.2.2.1
    rw [(hs x _ _ _ _).2.1, (hs x _ _ _ _).1,
      (hs x _ _ _ _).2.1, (hs x _ _ _ _).1, neg_neg]
  simp_rw [jMR D hD, aFt]
  simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib, mul_assoc]
  congr 2
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_comm
theorem wAy
    (hC : ai0.{u}) (F : bY n M J)
    (T₀ : ℝ) {t : ℝ} (ht : t ∈ interior J) (hτ : t - T₀ ≠ 0)
    (x : M) (a b : TangentSpace (𝓡 n) x) :
    let D := F.connection t
    let e := (F.metric t).orthonormalBasis x
    let P : r6 n M 3 := fun y z =>
      akR D y (z 0) (z 1) (z 2)
    F.aIL (fun s y z => aLs (F.connection s) (s - T₀) y
        (z 0) (z 1)) t x ![a, b] =
      2 * (∑ i, ∑ j, D.jW x a (e i) b (e j) *
        aLs D (t - T₀) x (e i) (e j)) +
      2 * (∑ i, ∑ j, D.e4 x (e i) (e j) *
        (D.j7 P x ![e i, e j, a, b] +
          D.j7 P x ![e i, e j, b, a])) +
      (∑ i, ∑ j, akR D x (e i) (e j) a * akR D x (e i) (e j) b) -
      2 * (∑ i, ∑ j, akR D x a (e i) (e j) * akR D x b (e j) (e i)) +
      2 * (∑ i, ∑ j, ∑ k, D.e4 x (e i) (e j) * D.e4 x (e i) (e k) *
        D.jW x a (e k) b (e j)) -
      D.e4 x a b / (2 * (t - T₀) ^ 2) := by
  have hM := wAv hC F T₀ ht hτ x a b
  have hP := wAg hC F ht x a b
  have pmv := wmi hC F ht x a b
  have hQ := wAz hC F T₀ ht hτ x a b
  have ate := wAx (F.connection t)
    (hC.acO n M (F.metric t) (F.connection t)) (t - T₀) x a b
  dsimp only at hM hP pmv hQ ate ⊢
  linarith only [hM, hP, pmv, hQ, ate]
end Poincare.bY.ad8
end
section
open scoped Manifold ContDiff Bundle BigOperators
namespace Poincare.bY.ad8
open PoincareMT
universe u
variable {n : ℕ} {N : Type u} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
theorem wzL
    {I : Type*} [Fintype I] (g : RiemannianMetric n N)
    {R : r6 n N 4} {P : r6 n N 3}
    {B : r6 n N 2}
    (hR : vX R) (hP : vX P)
    (hB : vX B) (x : N)
    (hpair : ∀ a b c d, R x ![a, b, c, d] = R x ![c, d, a, b])
    (fO : ∀ a b c d, R x ![a, b, c, d] = -R x ![b, a, c, d])
    (hlast : ∀ a b c d, R x ![a, b, c, d] = -R x ![a, b, d, c])
    (bgF : ∀ a b c, P x ![a, b, c] = -P x ![b, a, c])
    (hsymm : ∀ a b, B x ![a, b] = B x ![b, a])
    (hunit : letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : N → Type _) :=
        ⟨g.toRiemannianMetric⟩
      ∀ (e : Fin n → TangentSpace (𝓡 n) x), Orthonormal ℝ e →
      ∀ z : EuclideanSpace ℝ ((Fin n × Fin n) ⊕ Fin n), ‖z‖ = 1 →
        (∀ a b, z (Sum.inl (a, b)) = -z (Sum.inl (b, a))) →
        0 ≤ (∑ a, ∑ b, B x ![e a, e b] * z (Sum.inr a) * z (Sum.inr b)) +
          2 * (∑ a, ∑ b, ∑ c, P x ![e a, e b, e c] *
            z (Sum.inl (a, b)) * z (Sum.inr c)) +
          (∑ a, ∑ b, ∑ c, ∑ d, R x ![e a, e b, e c, e d] *
            z (Sum.inl (a, b)) * z (Sum.inl (c, d))))
    (e : I → TangentSpace (𝓡 n) x) :
    (Matrix.fromBlocks (fun ac bd : I × I => R x ![e ac.1, e ac.2, e bd.1, e bd.2])
      (fun ac d => P x ![e ac.1, e ac.2, e d])
      (fun c bd => P x ![e bd.1, e bd.2, e c])
      (fun a b => B x ![e a, e b])).PosSemidef := by
  classical
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : N → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hdim : Module.finrank ℝ (TangentSpace (𝓡 n) x) = n := finrank_euclideanSpace_fin
  let ι := finCongr hdim
  let b := (g.orthonormalBasis x).reindex ι
  have hp := pmh
    (fun a c d f => R x ![b a, b c, b d, b f])
    (fun a c d => P x ![b a, b c, b d]) (fun a c => B x ![b a, b c])
    (fun _ _ _ _ => hpair _ _ _ _) (fun _ _ _ _ => fO _ _ _ _)
    (fun _ _ _ _ => hlast _ _ _ _) (fun _ _ _ => bgF _ _ _)
    (fun _ _ => hsymm _ _) (hunit b b.orthonormal)
  let σ := Equiv.sumCongr (Equiv.prodCongr ι ι) ι
  have hp' := hp.submatrix σ
  apply lJk g hR hP hB x ?_ e
  convert hp' using 1
  ext (ac | a) (bd | d) <;>
    simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      σ, Equiv.sumCongr_apply, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd,
      Sum.map_inl, Sum.map_inr, b, OrthonormalBasis.reindex_apply, Equiv.symm_apply_apply]
theorem wzz
    (hC : ai0.{u}) {J : Set ℝ}
    (F : bY n N J) (g : RiemannianMetric n N)
    {t : ℝ} (ht : t ∈ interior J) (τ : ℝ) (x : N)
    (α : N → ℝ) (hα : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ α) (ψ : ℝ)
    (hunit : letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : N → Type _) :=
        ⟨g.toRiemannianMetric⟩
      ∀ (e : Fin n → TangentSpace (𝓡 n) x), Orthonormal ℝ e →
      ∀ z : EuclideanSpace ℝ ((Fin n × Fin n) ⊕ Fin n), ‖z‖ = 1 →
        (∀ a b, z (Sum.inl (a, b)) = -z (Sum.inl (b, a))) →
        0 ≤ (∑ a, ∑ b,
          (aLs (F.connection t) τ x (e a) (e b) +
            α x * (F.metric t).inner x (e a) (e b)) * z (Sum.inr a) * z (Sum.inr b)) +
          2 * (∑ a, ∑ b, ∑ c, akR (F.connection t) x (e a) (e b) (e c) *
            z (Sum.inl (a, b)) * z (Sum.inr c)) +
          (∑ a, ∑ b, ∑ c, ∑ d,
            ((F.connection t).jW x (e a) (e b) (e c) (e d) +
              ψ * bq7 (F.metric t) x ![e a, e b, e c, e d]) *
                z (Sum.inl (a, b)) * z (Sum.inl (c, d)))) :
    let b := (F.metric t).orthonormalBasis x
    (Matrix.fromBlocks
      (fun ac de : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) ×
          Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) =>
        (F.connection t).jW x (b ac.1) (b ac.2) (b de.1) (b de.2) +
          ψ * aNX ac.1 ac.2 de.1 de.2)
      (fun ac d => akR (F.connection t) x (b ac.1) (b ac.2) (b d))
      (fun c de => akR (F.connection t) x (b de.1) (b de.2) (b c))
      (fun a c => aLs (F.connection t) τ x (b a) (b c) +
        α x * (if a = c then 1 else 0))).PosSemidef := by
  let D := F.connection t
  have hD := hC.acO n N (F.metric t) D
  let R : r6 n N 4 := fun y v =>
    D.wX y v + ψ * bq7 (F.metric t) y v
  let P : r6 n N 3 := fun y v =>
    akR D y (v 0) (v 1) (v 2)
  let B : r6 n N 2 := fun y v =>
    aLs D τ y (v 0) (v 1) + α y * (F.metric t).inner y (v 0) (v 1)
  have hR : vX R :=
    hD.1.add ((gD9 (F.metric t)).const_mul ψ)
  have hP : vX P := dDD D hD
  have hB : vX B :=
    (ioA D hD τ).add
      (ipA (g := F.metric t) hα)
  have hpair (a b c d) : R x ![a, b, c, d] = R x ![c, d, a, b] := by
    change D.jW x a b c d + ψ * bq7 (F.metric t) x ![a, b, c, d] =
      D.jW x c d a b + ψ * bq7 (F.metric t) x ![c, d, a, b]
    rw [(hD.2.2.2.1 x a b c d).2.1]
    congr 1
    simp only [bq7, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    rw [(F.metric t).symm x c a, (F.metric t).symm x d b,
      (F.metric t).symm x c b, (F.metric t).symm x d a]
    ring
  have hlast (a b c d) : R x ![a, b, c, d] = -R x ![a, b, d, c] := by
    change D.jW x a b c d + ψ * bq7 (F.metric t) x ![a, b, c, d] =
      -(D.jW x a b d c + ψ * bq7 (F.metric t) x ![a, b, d, c])
    rw [(hD.2.2.2.1 x a b c d).1]
    simp only [bq7, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ring
  have fO (a b c d) : R x ![a, b, c, d] = -R x ![b, a, c, d] := by
    rw [hpair, hlast, hpair]
  have hp (a b c) : P x ![a, b, c] = -P x ![b, a, c] :=
    fkO D x a b c
  have hb (a b) : B x ![a, b] = B x ![b, a] := by
    change aLs D τ x a b + α x * (F.metric t).inner x a b =
      aLs D τ x b a + α x * (F.metric t).inner x b a
    rw [lJh hC J F t (interior_subset ht) τ x a b,
      (F.metric t).symm x a b]
  have h := wzL g hR hP hB x
    hpair fO hlast hp hb hunit ((F.metric t).orthonormalBasis x)
  simpa only [R, P, B, D, aO.wX,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons,
    fTZ, eS7] using h
theorem wzH
    (hC : ai0.{u}) {T₀ T₁ : ℝ}
    (F : bY n N (Set.Ioo T₀ T₁))
    (g : RiemannianMetric n N) {t : ℝ} (ht : t ∈ Set.Ioo T₀ T₁) (τ : ℝ) (x : N)
    (hunit : letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : N → Type _) :=
        ⟨g.toRiemannianMetric⟩
      ∀ (e : Fin n → TangentSpace (𝓡 n) x), Orthonormal ℝ e →
      ∀ z : EuclideanSpace ℝ ((Fin n × Fin n) ⊕ Fin n), ‖z‖ = 1 →
        (∀ a b, z (Sum.inl (a, b)) = -z (Sum.inl (b, a))) →
        0 ≤ (∑ a, ∑ b,
          aLs (F.connection t) τ x (e a) (e b) * z (Sum.inr a) * z (Sum.inr b)) +
          2 * (∑ a, ∑ b, ∑ c, akR (F.connection t) x (e a) (e b) (e c) *
            z (Sum.inl (a, b)) * z (Sum.inr c)) +
          (∑ a, ∑ b, ∑ c, ∑ d,
            (F.connection t).jW x (e a) (e b) (e c) (e d) *
              z (Sum.inl (a, b)) * z (Sum.inl (c, d)))) :
    dpm F t x τ := by
  classical
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : N → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let D := F.connection t
  have hD := hC.acO n N (F.metric t) D
  have hdim : Module.finrank ℝ (TangentSpace (𝓡 n) x) = n := finrank_euclideanSpace_fin
  let ι := finCongr hdim
  let b := (g.orthonormalBasis x).reindex ι
  let R := fun a c d e => D.jW x (b a) (b c) (b d) (b e)
  let P := fun a c d => akR D x (b a) (b c) (b d)
  let B := fun a c => aLs D τ x (b a) (b c)
  have hpair (a c d e) : R a c d e = R d e a c :=
    (hD.2.2.2.1 x _ _ _ _).2.1
  have hlast (a c d e) : R a c d e = -R a c e d :=
    (hD.2.2.2.1 x _ _ _ _).1
  have fO (a c d e) : R a c d e = -R c a d e := by
    rw [hpair, hlast, hpair]
  have hp (a c d) : P a c d = -P c a d := fkO D x _ _ _
  have hb (a c) : B a c = B c a :=
    lJh hC (Set.Ioo T₀ T₁) F t ht τ x _ _
  have hpos := pmh R P B
    hpair fO hlast hp hb (hunit b b.orthonormal)
  let σ := Equiv.sumCongr (Equiv.prodCongr ι ι) ι
  have hpos' := hpos.submatrix σ
  have hB := ioA D hD τ
  have hP := dDD D hD
  apply lJk g hD.1 hP hB x ?_
    ((F.metric t).orthonormalBasis x)
  convert hpos' using 1
  ext (ac | a) (bd | d) <;>
    simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      σ, Equiv.sumCongr_apply, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd,
      Sum.map_inl, Sum.map_inr,
      R, P, B, b, OrthonormalBasis.reindex_apply, Equiv.symm_apply_apply,
      aO.wX, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
end Poincare.bY.ad8
end
section
set_option maxHeartbeats 800000
open Set Filter Bundle
open scoped Manifold ContDiff Topology BigOperators
universe u
namespace Poincare.bY.ad8
open PoincareMT Poincare.VectorBundle
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
lemma lG1
    {A : Type*} [TopologicalSpace A] {k : ℕ}
    {T : ℝ → r6 n M k} (hT : ∀ s, vX (T s))
    {t : A → ℝ} {x : A → M} {q : A}
    (hreg : ∀ O : Set M, IsOpen O → x q ∈ O →
      ∀ X : Fin k → (y : M) → TangentSpace (𝓡 n) y,
      (∀ i, ContMDiffOn (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% (X i)) O) →
      ContinuousAt (fun p : ℝ × M => T p.1 p.2 (fun i => X i p.2)) (t q, x q))
    (ht : ContinuousAt t q) (hx : ContinuousAt x q)
    {X : (a : A) → Fin k → TangentSpace (𝓡 n) (x a)}
    (hX : ∀ i, ContinuousAt (fun a =>
      (⟨x a, X a i⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)))) q) :
    ContinuousAt (fun a => T (t a) (x a) (X a)) q := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let V := TangentSpace (𝓡 n) (M := M)
  let e := trivializationAt E V (x q)
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let S := e.localFrame b
  let C (a : A) (i : Fin k) (j : Fin n) := b.repr (e ⟨x a, X a i⟩).2 j
  have hxq : x q ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E V (x q)
  have hC (i : Fin k) (j : Fin n) : ContinuousAt (fun a => C a i j) q := by
    have he : ContinuousAt e (⟨x q, X q i⟩ : TotalSpace E V) :=
      e.continuousAt (show (⟨x q, X q i⟩ : TotalSpace E V) ∈ e.source from hxq)
    have heX : ContinuousAt (fun a : A => e ⟨x a, X a i⟩) q :=
      he.comp (f := fun a : A => (⟨x a, X a i⟩ : TotalSpace E V)) (hX i)
    exact ((b.coord j).toContinuousLinearMap.continuous.continuousAt.comp heX.snd)
  have hS (a : Fin k → Fin n) : ContinuousAt
      (fun p : ℝ × M => T p.1 p.2 (fun i => S (a i) p.2)) (t q, x q) :=
    hreg e.baseSet e.open_baseSet hxq _ (fun i => e.contMDiffOn_localFrame_baseSet ∞ b (a i))
  have hsum : ContinuousAt (fun z => ∑ a : Fin k → Fin n,
      (∏ i, C z i (a i)) * T (t z) (x z) (fun i => S (a i) (x z))) q :=
    tendsto_finsetSum _ fun a _ =>
      (tendsto_finsetProd _ fun i _ => hC i (a i)).mul
        ((hS a).comp (f := fun z : A => (t z, x z)) (ht.prodMk hx))
  apply hsum.congr_of_eventuallyEq
  filter_upwards [hx.eventually (e.open_baseSet.mem_nhds hxq)] with a ha
  obtain ⟨L, hL⟩ := (hT (t a)).1 (x a)
  simp_rw [hL]
  have hdecomp : X a = fun i => ∑ j : Fin n, C a i j • S j (x a) := by
    funext i
    have h := (e.basisAt b ha).sum_repr (X a i)
    simpa only [S, C, e.localFrame_apply_of_mem_baseSet b ha,
      Bundle.Trivialization.basisAt, Module.Basis.map_repr, LinearEquiv.symm_symm,
      LinearEquiv.trans_apply, Bundle.Trivialization.linearEquivAt_apply] using h.symm
  rw [hdecomp, L.map_sum]
  simp only [L.map_smul_univ, smul_eq_mul]
private lemma kKq {ι : Type} (x : M)
    (b : Module.Basis ι ℝ (TangentSpace (𝓡 n) x)) :
    ∀ᶠ y in 𝓝 x, ∃ c : Module.Basis ι ℝ (TangentSpace (𝓡 n) y),
      ∀ i, c i = FiberBundle.extend (EuclideanSpace ℝ (Fin n)) (b i) y := by
  let E := EuclideanSpace ℝ (Fin n)
  let V := TangentSpace (𝓡 n) (M := M)
  let e := trivializationAt E V x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E V x
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  let L := (e.continuousLinearEquivAt ℝ x hx).trans
    (e.continuousLinearEquivAt ℝ y hy).symm
  refine ⟨b.map L.toLinearEquiv, fun i => ?_⟩
  change (e.continuousLinearEquivAt ℝ y hy).symm
    ((e.continuousLinearEquivAt ℝ x hx) (b i)) = _
  rw [Bundle.Trivialization.symm_continuousLinearEquivAt_eq,
    Bundle.Trivialization.symmL_apply _ hy]
  rfl
private lemma phL {J : Set ℝ}
    (F : bY n M J) {t : ℝ} (ht : t ∈ interior J) {x : M}
    {X Y Z W : (y : M) → TangentSpace (𝓡 n) y}
    (hX : ContMDiffAt (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% X) x)
    (hY : ContMDiffAt (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% Y) x)
    (hZ : ContMDiffAt (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% Z) x)
    (hW : ContMDiffAt (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% W) x) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => (F.metric p.1).inner p.2
        ((F.connection p.1).connection Y p.2 (X p.2))
        ((F.connection p.1).connection W p.2 (Z p.2))) (t, x) := by
  classical
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨(F.metric t).toRiemannianMetric⟩
  let b := (F.metric t).orthonormalBasis x
  let e := fun i => FiberBundle.extend (EuclideanSpace ℝ (Fin n)) (b i)
  let G : ℝ × M → Matrix _ _ ℝ := fun p i j =>
    (F.metric p.1).inner p.2 (e i p.2) (e j p.2)
  have he (i) : ContMDiffAt (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% (e i)) x :=
    FiberBundle.contMDiffAt_extend (k := ∞) (𝓡 n) _ (b i)
  have hG (i j) := F.cq7 ht (he i) (he j)
  have hGx : G (t, x) = 1 := by
    ext i j
    change (F.metric t).inner x (e i x) (e j x) = _
    simp only [e, FiberBundle.extend_apply_self]
    exact b.inner_eq_ite i j
  have hi := Poincare.Manifold.d2r G (t, x) hG (by simp [hGx])
  have hA (i) := F.fMn ht hX hY (he i)
  have hB (j) := F.fMn ht hZ hW (he j)
  have hsum := ContMDiffAt.sum (t := Finset.univ) fun i _ =>
    ContMDiffAt.sum (t := Finset.univ) fun j _ => (hi i j).mul ((hA i).mul (hB j))
  apply hsum.congr_of_eventuallyEq
  have hsnd : Tendsto (Prod.snd : ℝ × M → M) (𝓝 (t, x)) (𝓝 x) := continuousAt_snd
  filter_upwards [hsnd.eventually (kKq x b.toBasis)] with p hp
  obtain ⟨c, hc⟩ := hp
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨(F.metric p.1).toRiemannianMetric⟩
  have h := kKr
    (((F.metric p.1).inner p.2 ((F.connection p.1).connection W p.2 (Z p.2))).toLinearMap)
    ((F.connection p.1).connection Y p.2 (X p.2)) c ((F.metric p.1).orthonormalBasis p.2)
  change (F.metric p.1).inner p.2 ((F.connection p.1).connection W p.2 (Z p.2))
    ((F.connection p.1).connection Y p.2 (X p.2)) =
    ∑ i, ∑ j, (Matrix.of (fun i j => (F.metric p.1).inner p.2 (c i) (c j)))⁻¹ i j *
      ((F.metric p.1).inner p.2 ((F.connection p.1).connection Y p.2 (X p.2)) (c i) *
        (F.metric p.1).inner p.2 ((F.connection p.1).connection W p.2 (Z p.2)) (c j)) at h
  rw [(F.metric p.1).symm] at h
  simp only [hc, OrthonormalBasis.coe_toBasis] at h
  convert h using 1
  rfl
lemma wm5 {J : Set ℝ}
    (hC : ai0.{u}) (F : bY n M J)
    {t : ℝ} (ht : t ∈ interior J) {x : M} {O : Set M} (hO : IsOpen O) (hx : x ∈ O)
    {X : Fin 4 → (y : M) → TangentSpace (𝓡 n) y}
    (hX : ∀ i, ContMDiffOn (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% (X i)) O) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => (F.connection p.1).jW p.2
        (X 0 p.2) (X 1 p.2) (X 2 p.2) (X 3 p.2)) (t, x) := by
  have hXa i := (hX i).contMDiffAt (hO.mem_nhds hx)
  have hA := Poincare.Manifold.emB
    (F.fMn ht (hXa 1) (hXa 3) (hXa 2)) (hXa 0)
  have hB := phL F ht (hXa 1) (hXa 3) (hXa 0) (hXa 2)
  have hC' := Poincare.Manifold.emB
    (F.fMn ht (hXa 0) (hXa 3) (hXa 2)) (hXa 1)
  have hD := phL F ht (hXa 0) (hXa 3) (hXa 1) (hXa 2)
  have hE := F.fMn ht
    (aO.cqZ (hXa 0) (hXa 1)) (hXa 3) (hXa 2)
  apply (((hA.sub hB).sub (hC'.sub hD)).sub hE).congr_of_eventuallyEq
  have hsnd : Tendsto (Prod.snd : ℝ × M → M) (𝓝 (t, x)) (𝓝 x) := continuousAt_snd
  filter_upwards [hsnd.eventually (hO.mem_nhds hx)] with p hp
  have hXp i := (hX i).contMDiffAt (hO.mem_nhds hp)
  let D := F.connection p.1
  have lG2 := D.mvfderiv_inner (X 0)
    ((D.aPr (hXp 1) (hXp 3)).mdifferentiableAt (by simp))
    ((hXp 2).mdifferentiableAt (by simp))
  have lG3 := D.mvfderiv_inner (X 1)
    ((D.aPr (hXp 0) (hXp 3)).mdifferentiableAt (by simp))
    ((hXp 2).mdifferentiableAt (by simp))
  have heq := (hC.acO n M (F.metric p.1) D).2.2.2.2
    O hO (X 0) (X 1) (X 3) (hX 0) (hX 1) (hX 3) p.2 hp
  unfold aO.jW
  rw [← heq]
  simp only [aO.abO, map_sub, _root_.sub_apply]
  unfold aO.aiR at lG2 lG3
  dsimp only [Pi.sub_apply, D] at lG2 lG3 ⊢
  linarith only [lG2, lG3]
abbrev bXA (n : ℕ) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] :=
  dcC (F := EuclideanSpace ℝ (Fin n)) (E := TangentSpace (𝓡 n) (M := M)) (Fin n) ×
    EuclideanSpace ℝ ((Fin n × Fin n) ⊕ Fin n)
noncomputable def fTv {J : Set ℝ} (F : bY n M J)
    (T₀ : ℝ) (t : ℝ) (q : bXA n M) : ℝ :=
  let x := q.1.val.1
  let e := bmX.vector q.1
  let U := fun a b => q.2 (Sum.inl (a, b))
  let W := fun a => q.2 (Sum.inr a)
  (∑ a, ∑ b, aLs (F.connection t) (t - T₀) x (e a) (e b) * W a * W b) +
    2 * (∑ a, ∑ b, ∑ c, akR (F.connection t) x (e a) (e b) (e c) * U a b * W c) +
    (∑ a, ∑ b, ∑ c, ∑ d,
      (F.connection t).jW x (e a) (e b) (e c) (e d) * U a b * U c d)
private lemma jLM {k : ℕ}
    {T : ℝ → r6 n M k} (hT : ∀ s, vX (T s))
    (t : ℝ) (q : bXA n M)
    (hreg : ∀ O : Set M, IsOpen O → q.1.val.1 ∈ O →
      ∀ X : Fin k → (y : M) → TangentSpace (𝓡 n) y,
      (∀ i, ContMDiffOn (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% (X i)) O) →
      ContinuousAt (fun p : ℝ × M => T p.1 p.2 (fun i => X i p.2)) (t, q.1.val.1))
    (a : Fin k → Fin n) :
    ContinuousAt (fun p : ℝ × bXA n M =>
      T p.1 p.2.1.val.1 (fun i => bmX.vector p.2.1 (a i))) (t, q) := by
  apply lG1 hT hreg continuousAt_fst
    ((continuous_fst.comp continuous_subtype_val).continuousAt.comp
      (f := fun p : ℝ × bXA n M => p.2.1) continuousAt_snd.fst)
  intro i
  exact (bmX.lG4 (F := EuclideanSpace ℝ (Fin n))
    (E := TangentSpace (𝓡 n)) (a i)).continuousAt.comp
      (f := fun p : ℝ × bXA n M => p.2.1) continuousAt_snd.fst
theorem wm6 {J : Set ℝ}
    (hC : ai0.{u}) (F : bY n M J) (T₀ : ℝ)
    {t : ℝ} (ht : t ∈ interior J) (hτ : t - T₀ ≠ 0) (q : bXA n M) :
    ContinuousAt (fun p : ℝ × bXA n M =>
      fTv F T₀ p.1 p.2) (t, q) := by
  have hD s := hC.acO n M (F.metric s) (F.connection s)
  have hM (a b : Fin n) : ContinuousAt (fun p : ℝ × bXA n M =>
      aLs (F.connection p.1) (p.1 - T₀) p.2.1.val.1
        (bmX.vector p.2.1 a) (bmX.vector p.2.1 b)) (t, q) := by
    exact jLM
      (fun s => ioA (F.connection s) (hD s) (s - T₀)) t q
      (fun O hO hx X hX => (phM hC F T₀ ht hτ
        (fun i => (hX i).contMDiffAt (hO.mem_nhds hx))).continuousAt) ![a, b]
  have hP (a b c : Fin n) : ContinuousAt (fun p : ℝ × bXA n M =>
      akR (F.connection p.1) p.2.1.val.1
        (bmX.vector p.2.1 a) (bmX.vector p.2.1 b)
        (bmX.vector p.2.1 c)) (t, q) := by
    exact jLM
      (fun s => dDD (F.connection s) (hD s)) t q
      (fun O hO hx X hX => (jLN hC F ht
        (fun i => (hX i).contMDiffAt (hO.mem_nhds hx))).continuousAt) ![a, b, c]
  have hR (a b c d : Fin n) : ContinuousAt (fun p : ℝ × bXA n M =>
      (F.connection p.1).jW p.2.1.val.1
        (bmX.vector p.2.1 a) (bmX.vector p.2.1 b)
        (bmX.vector p.2.1 c) (bmX.vector p.2.1 d)) (t, q) := by
    exact jLM (fun s => (hD s).1) t q
      (fun O hO hx X hX => (wm5 hC F ht hO hx hX).continuousAt)
      ![a, b, c, d]
  have hc (i : (Fin n × Fin n) ⊕ Fin n) : ContinuousAt
      (fun p : ℝ × bXA n M => p.2.2 i) (t, q) :=
    ((PiLp.continuous_apply 2 _ i).comp (continuous_snd.comp continuous_snd)).continuousAt
  have wm7 := tendsto_finsetSum Finset.univ fun a _ =>
    tendsto_finsetSum Finset.univ fun b _ => ((hM a b).mul (hc (Sum.inr a))).mul (hc (Sum.inr b))
  have ioB := tendsto_finsetSum Finset.univ fun a _ =>
    tendsto_finsetSum Finset.univ fun b _ => tendsto_finsetSum Finset.univ fun c _ =>
      ((hP a b c).mul (hc (Sum.inl (a, b)))).mul (hc (Sum.inr c))
  have lAK := tendsto_finsetSum Finset.univ fun a _ =>
    tendsto_finsetSum Finset.univ fun b _ => tendsto_finsetSum Finset.univ fun c _ =>
      tendsto_finsetSum Finset.univ fun d _ =>
        ((hR a b c d).mul (hc (Sum.inl (a, b)))).mul (hc (Sum.inl (c, d)))
  exact (wm7.add (continuousAt_const.mul ioB)).add lAK
noncomputable def dDF {J : Set ℝ} (F : bY n M J)
    (T₀ : ℝ) (φ : ℝ × M → ℝ) (ψ : ℝ → ℝ) (t : ℝ) (q : bXA n M) : ℝ :=
  let x := q.1.val.1
  let e := bmX.vector q.1
  let U := fun a b => q.2 (Sum.inl (a, b))
  let W := fun a => q.2 (Sum.inr a)
  fTv F T₀ t q +
    φ (t, x) * (∑ a, ∑ b, (F.metric t).inner x (e a) (e b) * W a * W b) +
    ψ t * (∑ a, ∑ b, ∑ c, ∑ d,
      bq7 (F.metric t) x ![e a, e b, e c, e d] * U a b * U c d)
theorem wm8 {J : Set ℝ}
    (hC : ai0.{u}) (F : bY n M J) (T₀ : ℝ)
    {φ : ℝ × M → ℝ} {ψ : ℝ → ℝ} {t : ℝ}
    (ht : t ∈ interior J) (hτ : t - T₀ ≠ 0) (q : bXA n M)
    (hφ : ContinuousAt φ (t, q.1.val.1)) (hψ : ContinuousAt ψ t) :
    ContinuousAt (fun p : ℝ × bXA n M =>
      dDF F T₀ φ ψ p.1 p.2) (t, q) := by
  have hg (a b : Fin n) : ContinuousAt (fun p : ℝ × bXA n M =>
      (F.metric p.1).inner p.2.1.val.1
        (bmX.vector p.2.1 a) (bmX.vector p.2.1 b)) (t, q) := by
    exact jLM
      (fun s => bES (F.metric s)) t q
      (fun O hO hx X hX => (F.cq7 ht
        ((hX 0).contMDiffAt (hO.mem_nhds hx)) ((hX 1).contMDiffAt (hO.mem_nhds hx))).continuousAt)
      ![a, b]
  have hI (a b c d : Fin n) : ContinuousAt (fun p : ℝ × bXA n M =>
      bq7 (F.metric p.1) p.2.1.val.1
        ![bmX.vector p.2.1 a, bmX.vector p.2.1 b,
          bmX.vector p.2.1 c, bmX.vector p.2.1 d]) (t, q) :=
    (((hg a c).mul (hg b d)).sub ((hg a d).mul (hg b c))).div_const 2
  have hc (i : (Fin n × Fin n) ⊕ Fin n) : ContinuousAt
      (fun p : ℝ × bXA n M => p.2.2 i) (t, q) :=
    ((PiLp.continuous_apply 2 _ i).comp (continuous_snd.comp continuous_snd)).continuousAt
  have wm9 := tendsto_finsetSum Finset.univ fun a _ =>
    tendsto_finsetSum Finset.univ fun b _ => ((hg a b).mul (hc (Sum.inr a))).mul (hc (Sum.inr b))
  have dmg := tendsto_finsetSum Finset.univ fun a _ =>
    tendsto_finsetSum Finset.univ fun b _ => tendsto_finsetSum Finset.univ fun c _ =>
      tendsto_finsetSum Finset.univ fun d _ =>
        ((hI a b c d).mul (hc (Sum.inl (a, b)))).mul (hc (Sum.inl (c, d)))
  have hx : ContinuousAt (fun p : ℝ × bXA n M => p.2.1.val.1) (t, q) :=
    (continuous_fst.comp continuous_subtype_val).continuousAt.comp
      (f := fun p : ℝ × bXA n M => p.2.1) continuousAt_snd.fst
  have hφ' : ContinuousAt (fun p : ℝ × bXA n M => φ (p.1, p.2.1.val.1))
      (t, q) := hφ.comp (f := fun p : ℝ × bXA n M => (p.1, p.2.1.val.1))
        (continuousAt_fst.prodMk hx)
  exact ((wm6 hC F T₀ ht hτ q).add
    (hφ'.mul wm9)).add ((hψ.comp continuousAt_fst).mul dmg)
end Poincare.bY.ad8
end
section
set_option synthInstance.maxHeartbeats 400000
open scoped Manifold ContDiff Bundle Topology
open Filter Set
namespace PoincareMT.bY
theorem znA
    {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {J : Set ℝ} (aeN : ℕ → bY n M J)
    (g : ℝ → RiemannianMetric n M)
    (hJ : IsOpen J) (hg : RiemannianMetric.ahF g J)
    (qO : ∀ (x : M) (r : ℕ)
      (K : Set (ℝ × EuclideanSpace ℝ (Fin n))), IsCompact K →
      K ⊆ J ×ˢ (extChartAt (𝓡 n) x).target →
      TendstoUniformlyOn
        (fun k => iteratedFDeriv ℝ r
          (fun p : ℝ × EuclideanSpace ℝ (Fin n) =>
            ((aeN k).metric p.1).c7 (extChartAt (𝓡 n) x).symm p.2))
        (iteratedFDeriv ℝ r
          (fun p : ℝ × EuclideanSpace ℝ (Fin n) =>
            (g p.1).c7 (extChartAt (𝓡 n) x).symm p.2)) atTop K) :
    ∃ F : bY n M J, F.metric = g := by
  apply zpm aeN g hJ hg
  intro x r a b K hK hKU
  let U := J ×ˢ (extChartAt (𝓡 n) x).target
  have hU : IsOpen U := hJ.prod (isOpen_extChartAt_target x)
  have hsmooth (G : ℝ → RiemannianMetric n M)
      (hG : RiemannianMetric.ahF G J) :
      ContDiffOn ℝ ∞
        (fun p : ℝ × EuclideanSpace ℝ (Fin n) =>
          (G p.1).c7 (extChartAt (𝓡 n) x).symm p.2) U := by
    intro p hp
    exact (hG.cbK hJ
      ((contMDiffWithinAt_extChartAt_symm_target (n := ∞) x hp.2).contMDiffAt
        (extChartAt_target_mem_nhds' hp.2)) hp.1).contDiffWithinAt
  let L : (EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin n) ℝ b)).comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
        (EuclideanSpace.basisFun (Fin n) ℝ a))
  have h := Poincare.Analysis.Calculus.eSh
    L hU (hsmooth g hg)
    (fun p hp => ⟨U, hU, hp,
      Eventually.of_forall (fun k => hsmooth (aeN k).metric (aeN k).smooth)⟩)
    (qO x)
  exact h.2 r K hK hKU
end PoincareMT.bY
end
section
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1800000
open scoped Manifold ContDiff Bundle Topology BigOperators
open Bundle Manifold Set
universe u
namespace PoincareMT.bY.Local
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
theorem vOM
    {g : RiemannianMetric n M} (D : aO g) (x0 : M) :
    let V := EuclideanSpace ℝ (Fin n)
    let e := trivializationAt V (TangentSpace (𝓡 n)) x0
    let b0 := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let E := e.localFrame b0
    let G := fun y : M =>
      ContinuousLinearMap.inCoordinates V (TangentSpace (𝓡 n))
        (V →L[ℝ] ℝ) (fun z => TangentSpace (𝓡 n) z →L[ℝ] ℝ)
        x0 y x0 y (g.inner y)
    let a := fun (y : M) (i j : Fin n) =>
      (ContinuousLinearMap.inverse (G y) (EuclideanSpace.proj j)) i
    let N := fun (P Q : (y : M) → TangentSpace (𝓡 n) y) (y : M) =>
      D.connection Q y (P y)
    let R := fun (A B C : (y : M) → TangentSpace (𝓡 n) y) (y : M) =>
      D.abO A B C y
    let K := fun (P A B C : (y : M) → TangentSpace (𝓡 n) y) (y : M) =>
      N P (R A B C) y - R (N P A) B C y -
        R A (N P B) C y - R A B (N P C) y
    let H := fun (P Q A B C : (y : M) → TangentSpace (𝓡 n) y) (y : M) =>
      N P (K Q A B C) y - K (N P Q) A B C y -
        K Q (N P A) B C y - K Q A (N P B) C y - K Q A B (N P C) y
    ∀ {x : M}, x ∈ e.baseSet →
      ∀ A B C : (y : M) → TangentSpace (𝓡 n) y,
      ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% A) e.baseSet →
      ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% B) e.baseSet →
      ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% C) e.baseSet →
      let b := g.orthonormalBasis x
      let ext := fun v : TangentSpace (𝓡 n) x => FiberBundle.extend V v
      (∑ r, H (ext (b r)) (ext (b r)) (ext (A x)) (ext (B x)) (ext (C x)) x) =
        ∑ i, ∑ j, a x i j • H (E i) (E j) A B C x := by
  classical
  letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsManifold (𝓡 n) (∞ + 1) M := by
    simpa using (inferInstance : IsManifold (𝓡 n) ∞ M)
  letI : IsManifold (𝓡 n) (minSmoothness ℝ 2) M :=
    IsManifold.of_le (n := ∞) (by
      simpa only [minSmoothness_of_isRCLikeNormedField] using
        (ENat.LEInfty.out (m := (2 : ℕ∞ω))))
  dsimp only
  let V := EuclideanSpace ℝ (Fin n)
  let e := trivializationAt V (TangentSpace (𝓡 n)) x0
  let b0 := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let E := e.localFrame b0
  let theta := e.localFrameCoeff (𝓡 n) b0
  let G := fun y : M =>
    ContinuousLinearMap.inCoordinates V (TangentSpace (𝓡 n))
      (V →L[ℝ] ℝ) (fun z => TangentSpace (𝓡 n) z →L[ℝ] ℝ)
      x0 y x0 y (g.inner y)
  let a := fun (y : M) (i j : Fin n) =>
    (ContinuousLinearMap.inverse (G y) (EuclideanSpace.proj j)) i
  let N := fun (P Q : (y : M) → TangentSpace (𝓡 n) y) (y : M) =>
    D.connection Q y (P y)
  let R := fun (A B C : (y : M) → TangentSpace (𝓡 n) y) (y : M) =>
    D.abO A B C y
  let K := fun (P A B C : (y : M) → TangentSpace (𝓡 n) y) (y : M) =>
    N P (R A B C) y - R (N P A) B C y -
      R A (N P B) C y - R A B (N P C) y
  let H := fun (P Q A B C : (y : M) → TangentSpace (𝓡 n) y) (y : M) =>
    N P (K Q A B C) y - K (N P Q) A B C y -
      K Q (N P A) B C y - K Q A (N P B) C y - K Q A B (N P C) y
  intro x hx A B C hA hB hC
  let b := g.orthonormalBasis x
  let ext := fun v : TangentSpace (𝓡 n) x => FiberBundle.extend V v
  change (∑ r, H (ext (b r)) (ext (b r)) (ext (A x)) (ext (B x)) (ext (C x)) x) =
    ∑ i, ∑ j, a x i j • H (E i) (E j) A B C x
  let ex := trivializationAt V (TangentSpace (𝓡 n)) x
  let U := e.baseSet ∩ ex.baseSet
  have hU : IsOpen U := e.open_baseSet.inter ex.open_baseSet
  have hxU : x ∈ U := ⟨hx, FiberBundle.mem_baseSet_trivializationAt' x⟩
  let S := fun W : (y : M) → TangentSpace (𝓡 n) y =>
    ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% W) U
  have hAS : S A := hA.mono inter_subset_left
  have hBS : S B := hB.mono inter_subset_left
  have hCS : S C := hC.mono inter_subset_left
  have hE (i : Fin n) : S (E i) :=
    (e.contMDiffOn_localFrame_baseSet (I := 𝓡 n) ∞ b0 i).mono inter_subset_left
  have biN (v : TangentSpace (𝓡 n) x) : S (ext v) := by
    have hext : ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞
        (T% (ext v)) ex.baseSet := by
      rw [ex.contMDiffOn_section_baseSet_iff (IB := 𝓡 n) (n := ∞)]
      apply (contMDiffOn_const (c := (ex ⟨x, v⟩).2)).congr
      intro y hy
      change (ex ⟨y, ex.symm y (ex ⟨x, v⟩).2⟩).2 = (ex ⟨x, v⟩).2
      simpa only using congrArg Prod.snd (ex.apply_mk_symm hy (ex ⟨x, v⟩).2)
    exact hext.mono inter_subset_right
  have doM (v : TangentSpace (𝓡 n) x) : ext v x = v :=
    FiberBundle.extend_apply_self _ _
  have hmd (W : (y : M) → TangentSpace (𝓡 n) y) (hW : S W)
      {y : M} (hy : y ∈ U) :
      MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) (T% W) y :=
    (hW.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
  have hN (P Q : (y : M) → TangentSpace (𝓡 n) y)
      (hP : S P) (hQ : S Q) : S (N P Q) :=
    D.baN hU P Q hP hQ
  have hR (P Q W : (y : M) → TangentSpace (𝓡 n) y)
      (hP : S P) (hQ : S Q) (hW : S W) : S (R P Q W) := by
    have hbr : S (VectorField.mlieBracket (𝓡 n) P Q) := by
      intro y hy
      exact ((hP.contMDiffAt (hU.mem_nhds hy)).mlieBracket_vectorField
        (hQ.contMDiffAt (hU.mem_nhds hy)) (m := ⊤) (n := ⊤)
        (by simp)).contMDiffWithinAt
    exact ((hN P _ hP (hN Q W hQ hW)).sub_section
      (hN Q _ hQ (hN P W hP hW))).sub_section (hN _ W hbr hW)
  have hK (P Q W Z : (y : M) → TangentSpace (𝓡 n) y)
      (hP : S P) (hQ : S Q) (hW : S W) (hZ : S Z) : S (K P Q W Z) :=
    (((hN P _ hP (hR Q W Z hQ hW hZ)).sub_section
      (hR _ W Z (hN P Q hP hQ) hW hZ)).sub_section
      (hR Q _ Z hQ (hN P W hP hW) hZ)).sub_section
      (hR Q W _ hQ hW (hN P Z hP hZ))
  choose T hT using fun y : M => fQ7 D y
  have heval (P Q W Z : (y : M) → TangentSpace (𝓡 n) y)
      (hP : S P) (hQ : S Q) (hW : S W) (hZ : S Z)
      {y : M} (hy : y ∈ U) :
      K P Q W Z y = T y (P y) (Q y) (W y) (Z y) :=
    (hT y hU P Q W Z hP hQ hW hZ hy).symm
  let q := fun (i : Fin n) (W : (y : M) → TangentSpace (𝓡 n) y) y =>
    theta i y (W y)
  have cFY (i : Fin n) (W : (y : M) → TangentSpace (𝓡 n) y) (hW : S W) :
      MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) (q i W) x :=
    ((contMDiffOn_localFrameCoeff b0 hU inter_subset_left hW i).contMDiffAt
      (hU.mem_nhds hxU)).mdifferentiableAt (by simp)
  have hrec (W : (y : M) → TangentSpace (𝓡 n) y)
      {y : M} (hy : y ∈ U) : W y = ∑ i, q i W y • E i y :=
    e.eq_sum_localFrameCoeff_smul (I := 𝓡 n) (b := b0) hy.1
  have hlin (L : TangentSpace (𝓡 n) x →ₗ[ℝ] TangentSpace (𝓡 n) x)
      (W : (y : M) → TangentSpace (𝓡 n) y) :
      L (W x) = ∑ i, q i W x • L (E i x) := by
    rw [hrec W hxU, map_sum]
    simp only [map_smul]
  have hc := D.connection.isCovariantDerivativeOn (s := univ)
  have cIV (W : Fin n → (y : M) → TangentSpace (𝓡 n) y)
      (hW : ∀ i, MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) (T% (W i)) x)
      (v : TangentSpace (𝓡 n) x) :
      D.connection (fun y => ∑ i, W i y) x v = ∑ i, D.connection (W i) x v := by
    have aux (s : Finset (Fin n)) :
        D.connection (fun y => ∑ i ∈ s, W i y) x v = ∑ i ∈ s, D.connection (W i) x v := by
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        change D.connection 0 x v = 0
        rw [hc.zero, zero_apply]
      | @insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        change D.connection (W i + fun y => ∑ j ∈ s, W j y) x v = _
        rw [hc.add (hW i) (MDifferentiableAt.sum_section fun j _ => hW j), add_apply, ih]
    exact aux Finset.univ
  have hframe (P Q : (y : M) → TangentSpace (𝓡 n) y)
      (Z : Fin n → (y : M) → TangentSpace (𝓡 n) y) (f : Fin n → M → ℝ)
      (hQ : S Q) (hZ : ∀ i, S (Z i))
      (hf : ∀ i, MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) (f i) x)
      (heq : ∀ y ∈ U, Q y = ∑ i, f i y • Z i y) :
      N P Q x = ∑ i, (f i x • N P (Z i) x +
        mvfderiv (𝓡 n) (f i) x (P x) • Z i x) := by
    have hs (i : Fin n) : MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V))
        (T% ((f i) • Z i)) x := (hf i).smul_section (hmd _ (hZ i) hxU)
    have hloc := hc.congr_of_eventuallyEq (hmd Q hQ hxU)
      (MDifferentiableAt.sum_section fun i _ => hs i) Filter.univ_mem
      (Filter.eventuallyEq_of_mem (hU.mem_nhds hxU) heq)
    calc
      _ = D.connection (fun y => ∑ i, f i y • Z i y) x (P x) :=
        congrArg (fun L => L (P x)) hloc
      _ = ∑ i, D.connection ((f i) • Z i) x (P x) :=
        cIV (fun i => (f i) • Z i) hs (P x)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        simpa only [N, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply] using
          congrArg (fun L => L (P x)) (hc.leibniz (hmd _ (hZ i) hxU) (hf i))
  have hdiff
      (F : ((y : M) → TangentSpace (𝓡 n) y) → (y : M) → TangentSpace (𝓡 n) y)
      (L : (y : M) → TangentSpace (𝓡 n) y →ₗ[ℝ] TangentSpace (𝓡 n) y)
      (hF : ∀ Q, S Q → S (F Q))
      (hFL : ∀ Q, S Q → ∀ y ∈ U, F Q y = L y (Q y))
      (P Q : (y : M) → TangentSpace (𝓡 n) y) (hQ : S Q) :
      N P (F Q) x - L x (N P Q x) =
        ∑ i, q i Q x • (N P (F (E i)) x - L x (N P (E i) x)) := by
    have hFeq (y : M) (hy : y ∈ U) : F Q y = ∑ i, q i Q y • F (E i) y := by
      rw [hFL Q hQ y hy, hrec Q hy, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul, hFL (E i) (hE i) y hy]
    rw [hframe P (F Q) (fun i => F (E i)) (fun i => q i Q)
      (hF Q hQ) (fun i => hF (E i) (hE i)) (fun i => cFY i Q hQ) hFeq,
      hframe P Q E (fun i => q i Q) hQ hE (fun i => cFY i Q hQ)
        (fun y hy => hrec Q hy), map_sum]
    simp only [map_add, map_smul]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [hFL (E i) (hE i) x hxU, smul_sub]
    module
  have hHP (P Q A B C : (y : M) → TangentSpace (𝓡 n) y)
      (hP : S P) (hQ : S Q) (hA : S A) (hB : S B) (hC : S C) :
      H P Q A B C x = ∑ i, q i P x • H (E i) Q A B C x := by
    let L : TangentSpace (𝓡 n) x →ₗ[ℝ] TangentSpace (𝓡 n) x :=
      (D.connection (K Q A B C) x).toLinearMap -
        ((((T x).flip (A x)).flip (B x)).flip (C x)).comp (D.connection Q x).toLinearMap -
        (((T x (Q x)).flip (B x)).flip (C x)).comp (D.connection A x).toLinearMap -
        ((T x (Q x) (A x)).flip (C x)).comp (D.connection B x).toLinearMap -
        (T x (Q x) (A x) (B x)).comp (D.connection C x).toLinearMap
    have zF (W : (y : M) → TangentSpace (𝓡 n) y) (hW : S W) :
        H W Q A B C x = L (W x) := by
      dsimp only [H]
      rw [heval (N W Q) A B C (hN W Q hW hQ) hA hB hC hxU,
        heval Q (N W A) B C hQ (hN W A hW hA) hB hC hxU,
        heval Q A (N W B) C hQ hA (hN W B hW hB) hC hxU,
        heval Q A B (N W C) hQ hA hB (hN W C hW hC) hxU]
      rfl
    rw [zF P hP, hlin L P]
    apply Finset.sum_congr rfl
    intro i _
    rw [zF (E i) (hE i)]
  have hHQ (P Q A B C : (y : M) → TangentSpace (𝓡 n) y)
      (hP : S P) (hQ : S Q) (hA : S A) (hB : S B) (hC : S C) :
      H P Q A B C x = ∑ i, q i Q x • H P (E i) A B C x := by
    let L := fun y => (((T y).flip (A y)).flip (B y)).flip (C y)
    let La := (((T x).flip (N P A x)).flip (B x)).flip (C x)
    let Lb := (((T x).flip (A x)).flip (N P B x)).flip (C x)
    let Lc := (((T x).flip (A x)).flip (B x)).flip (N P C x)
    have zF (W : (y : M) → TangentSpace (𝓡 n) y) (hW : S W) :
        H P W A B C x = (N P (K W A B C) x - L x (N P W x)) -
          La (W x) - Lb (W x) - Lc (W x) := by
      dsimp only [H]
      rw [heval (N P W) A B C (hN P W hP hW) hA hB hC hxU,
        heval W (N P A) B C hW (hN P A hP hA) hB hC hxU,
        heval W A (N P B) C hW hA (hN P B hP hB) hC hxU,
        heval W A B (N P C) hW hA hB (hN P C hP hC) hxU]
      rfl
    rw [zF Q hQ, hdiff (fun W => K W A B C) L
      (fun W hW => hK W A B C hW hA hB hC)
      (fun W hW y hy => heval W A B C hW hA hB hC hy) P Q hQ,
      hlin La Q, hlin Lb Q, hlin Lc Q,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [zF (E i) (hE i)]
    simp only [smul_sub]
  have hHA (P Q A B C : (y : M) → TangentSpace (𝓡 n) y)
      (hP : S P) (hQ : S Q) (hA : S A) (hB : S B) (hC : S C) :
      H P Q A B C x = ∑ i, q i A x • H P Q (E i) B C x := by
    let L := fun y => ((T y (Q y)).flip (B y)).flip (C y)
    let Lq := ((T x (N P Q x)).flip (B x)).flip (C x)
    let Lb := ((T x (Q x)).flip (N P B x)).flip (C x)
    let Lc := ((T x (Q x)).flip (B x)).flip (N P C x)
    have zF (W : (y : M) → TangentSpace (𝓡 n) y) (hW : S W) :
        H P Q W B C x = (N P (K Q W B C) x - L x (N P W x)) -
          Lq (W x) - Lb (W x) - Lc (W x) := by
      dsimp only [H]
      rw [heval (N P Q) W B C (hN P Q hP hQ) hW hB hC hxU,
        heval Q (N P W) B C hQ (hN P W hP hW) hB hC hxU,
        heval Q W (N P B) C hQ hW (hN P B hP hB) hC hxU,
        heval Q W B (N P C) hQ hW hB (hN P C hP hC) hxU]
      dsimp only [L, Lq, Lb, Lc, LinearMap.flip_apply]
      module
    rw [zF A hA, hdiff (fun W => K Q W B C) L
      (fun W hW => hK Q W B C hQ hW hB hC)
      (fun W hW y hy => heval Q W B C hQ hW hB hC hy) P A hA,
      hlin Lq A, hlin Lb A, hlin Lc A,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [zF (E i) (hE i)]
    simp only [smul_sub]
  have hHB (P Q A B C : (y : M) → TangentSpace (𝓡 n) y)
      (hP : S P) (hQ : S Q) (hA : S A) (hB : S B) (hC : S C) :
      H P Q A B C x = ∑ i, q i B x • H P Q A (E i) C x := by
    let L := fun y => (T y (Q y) (A y)).flip (C y)
    let Lq := (T x (N P Q x) (A x)).flip (C x)
    let La := (T x (Q x) (N P A x)).flip (C x)
    let Lc := (T x (Q x) (A x)).flip (N P C x)
    have zF (W : (y : M) → TangentSpace (𝓡 n) y) (hW : S W) :
        H P Q A W C x = (N P (K Q A W C) x - L x (N P W x)) -
          Lq (W x) - La (W x) - Lc (W x) := by
      dsimp only [H]
      rw [heval (N P Q) A W C (hN P Q hP hQ) hA hW hC hxU,
        heval Q (N P A) W C hQ (hN P A hP hA) hW hC hxU,
        heval Q A (N P W) C hQ hA (hN P W hP hW) hC hxU,
        heval Q A W (N P C) hQ hA hW (hN P C hP hC) hxU]
      dsimp only [L, Lq, La, Lc, LinearMap.flip_apply]
      module
    rw [zF B hB, hdiff (fun W => K Q A W C) L
      (fun W hW => hK Q A W C hQ hA hW hC)
      (fun W hW y hy => heval Q A W C hQ hA hW hC hy) P B hB,
      hlin Lq B, hlin La B, hlin Lc B,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [zF (E i) (hE i)]
    simp only [smul_sub]
  have hHC (P Q A B C : (y : M) → TangentSpace (𝓡 n) y)
      (hP : S P) (hQ : S Q) (hA : S A) (hB : S B) (hC : S C) :
      H P Q A B C x = ∑ i, q i C x • H P Q A B (E i) x := by
    let L := fun y => T y (Q y) (A y) (B y)
    let Lq := T x (N P Q x) (A x) (B x)
    let La := T x (Q x) (N P A x) (B x)
    let Lb := T x (Q x) (A x) (N P B x)
    have zF (W : (y : M) → TangentSpace (𝓡 n) y) (hW : S W) :
        H P Q A B W x = (N P (K Q A B W) x - L x (N P W x)) -
          Lq (W x) - La (W x) - Lb (W x) := by
      dsimp only [H]
      rw [heval (N P Q) A B W (hN P Q hP hQ) hA hB hW hxU,
        heval Q (N P A) B W hQ (hN P A hP hA) hB hW hxU,
        heval Q A (N P B) W hQ hA (hN P B hP hB) hW hxU,
        heval Q A B (N P W) hQ hA hB (hN P W hP hW) hxU]
      dsimp only [L, Lq, La, Lb]
      module
    rw [zF C hC, hdiff (fun W => K Q A B W) L
      (fun W hW => hK Q A B W hQ hA hB hW)
      (fun W hW y hy => heval Q A B W hQ hA hB hW hy) P C hC,
      hlin Lq C, hlin La C, hlin Lb C,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [zF (E i) (hE i)]
    simp only [smul_sub]
  have vQz (i j : Fin n) :
      H (E i) (E j) (ext (A x)) (ext (B x)) (ext (C x)) x =
        H (E i) (E j) A B C x := by
    rw [hHA _ _ _ _ _ (hE i) (hE j) (biN _) (biN _) (biN _),
      hHA _ _ _ _ _ (hE i) (hE j) hAS hBS hCS]
    apply Finset.sum_congr rfl
    intro k _
    simp only [q, doM]
    congr 1
    rw [hHB _ _ _ _ _ (hE i) (hE j) (hE k) (biN _) (biN _),
      hHB _ _ _ _ _ (hE i) (hE j) (hE k) hBS hCS]
    apply Finset.sum_congr rfl
    intro l _
    simp only [q, doM]
    congr 1
    rw [hHC _ _ _ _ _ (hE i) (hE j) (hE k) (hE l) (biN _),
      hHC _ _ _ _ _ (hE i) (hE j) (hE k) (hE l) hCS]
    simp only [q, doM]
  have ate (i j : Fin n) :
      (∑ r, theta i x (b r) * theta j x (b r)) = a x i j := by
    exact (cR0 g x0 x hx i j).symm
  have vQA (r) :
      H (ext (b r)) (ext (b r)) (ext (A x)) (ext (B x)) (ext (C x)) x =
        ∑ i, ∑ j, (theta i x (b r) * theta j x (b r)) • H (E i) (E j) A B C x := by
    rw [hHP _ _ _ _ _ (biN _) (biN _) (biN _) (biN _) (biN _)]
    apply Finset.sum_congr rfl
    intro i _
    rw [hHQ _ _ _ _ _ (hE i) (biN _) (biN _) (biN _) (biN _), Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [vQz i j]
    simp only [q, doM, smul_smul]
  simp_rw [vQA]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_smul, ate]
theorem vON
    {g : RiemannianMetric n M} (D : aO g) (x0 : M) :
    let V := EuclideanSpace ℝ (Fin n)
    let c := chartAt V x0
    let e := trivializationAt V (TangentSpace (𝓡 n)) x0
    let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let E := e.localFrame b
    let theta := e.localFrameCoeff (𝓡 n) b
    let G := fun y : M =>
      ContinuousLinearMap.inCoordinates V (TangentSpace (𝓡 n))
        (V →L[ℝ] ℝ) (fun z => TangentSpace (𝓡 n) z →L[ℝ] ℝ)
        x0 y x0 y (g.inner y)
    let a := fun (y : M) (i j : Fin n) =>
      (ContinuousLinearMap.inverse (G y) (EuclideanSpace.proj j)) i
    let N := fun (P Q : (y : M) → TangentSpace (𝓡 n) y) (y : M) =>
      D.connection Q y (P y)
    let R := fun (A B C : (y : M) → TangentSpace (𝓡 n) y) (y : M) =>
      D.abO A B C y
    let K := fun (P A B C : (y : M) → TangentSpace (𝓡 n) y) (y : M) =>
      N P (R A B C) y - R (N P A) B C y -
        R A (N P B) C y - R A B (N P C) y
    let H := fun (P Q A B C : (y : M) → TangentSpace (𝓡 n) y) (y : M) =>
      N P (K Q A B C) y - K (N P Q) A B C y -
        K Q (N P A) B C y - K Q A (N P B) C y - K Q A B (N P C) y
    let W := fun (i : Fin n) (A B C : (y : M) → TangentSpace (𝓡 n) y) (y : M) =>
      ∑ j, a y i j • K (E j) A B C y
    let Gamma := fun (y : M) (i j l : Fin n) => theta l y (N (E i) (E j) y)
    ∀ z ∈ c.target, ∀ A B C : (y : M) → TangentSpace (𝓡 n) y,
      ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% A) e.baseSet →
      ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% B) e.baseSet →
      ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% C) e.baseSet →
      let x := c.symm z
      (∑ i, ∑ j, a x i j • H (E i) (E j) A B C x) =
        ∑ i, (N (E i) (W i A B C) x - W i (N (E i) A) B C x -
          W i A (N (E i) B) C x - W i A B (N (E i) C) x +
          ∑ p, Gamma x i p i • W p A B C x) := by
  classical
  letI : IsManifold (𝓡 n) (∞ + 1) M := by
    simpa using (inferInstance : IsManifold (𝓡 n) ∞ M)
  letI : IsManifold (𝓡 n) (minSmoothness ℝ 2) M :=
    IsManifold.of_le (n := ∞) (by
      simpa only [minSmoothness_of_isRCLikeNormedField] using
        (ENat.LEInfty.out (m := (2 : ℕ∞ω))))
  dsimp only
  let V := EuclideanSpace ℝ (Fin n)
  let c := chartAt V x0
  let e := trivializationAt V (TangentSpace (𝓡 n)) x0
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let E := e.localFrame b
  let theta := e.localFrameCoeff (𝓡 n) b
  let G := fun y : M =>
    ContinuousLinearMap.inCoordinates V (TangentSpace (𝓡 n))
      (V →L[ℝ] ℝ) (fun z => TangentSpace (𝓡 n) z →L[ℝ] ℝ)
      x0 y x0 y (g.inner y)
  let a := fun (y : M) (i j : Fin n) =>
    (ContinuousLinearMap.inverse (G y) (EuclideanSpace.proj j)) i
  let N := fun (P Q : (y : M) → TangentSpace (𝓡 n) y) (y : M) =>
    D.connection Q y (P y)
  let R := fun (A B C : (y : M) → TangentSpace (𝓡 n) y) (y : M) =>
    D.abO A B C y
  let K := fun (P A B C : (y : M) → TangentSpace (𝓡 n) y) (y : M) =>
    N P (R A B C) y - R (N P A) B C y -
      R A (N P B) C y - R A B (N P C) y
  let H := fun (P Q A B C : (y : M) → TangentSpace (𝓡 n) y) (y : M) =>
    N P (K Q A B C) y - K (N P Q) A B C y -
      K Q (N P A) B C y - K Q A (N P B) C y - K Q A B (N P C) y
  let W := fun (i : Fin n) (A B C : (y : M) → TangentSpace (𝓡 n) y) (y : M) =>
    ∑ j, a y i j • K (E j) A B C y
  let Gamma := fun (y : M) (i j l : Fin n) => theta l y (N (E i) (E j) y)
  let S := fun Y : (y : M) → TangentSpace (𝓡 n) y =>
    ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% Y) e.baseSet
  have hE (i : Fin n) : S (E i) :=
    e.contMDiffOn_localFrame_baseSet (I := 𝓡 n) ∞ b i
  have hN (P Q : (y : M) → TangentSpace (𝓡 n) y)
      (hP : S P) (hQ : S Q) : S (N P Q) :=
    D.baN e.open_baseSet P Q hP hQ
  have hR (P Q Y : (y : M) → TangentSpace (𝓡 n) y)
      (hP : S P) (hQ : S Q) (hY : S Y) : S (R P Q Y) := by
    have hbr : S (VectorField.mlieBracket (𝓡 n) P Q) := by
      intro y hy
      exact ((hP.contMDiffAt (e.open_baseSet.mem_nhds hy)).mlieBracket_vectorField
        (hQ.contMDiffAt (e.open_baseSet.mem_nhds hy)) (m := ⊤) (n := ⊤)
        (by simp)).contMDiffWithinAt
    exact ((hN P _ hP (hN Q Y hQ hY)).sub_section
      (hN Q _ hQ (hN P Y hP hY))).sub_section (hN _ Y hbr hY)
  have hK (P Q Y Z : (y : M) → TangentSpace (𝓡 n) y)
      (hP : S P) (hQ : S Q) (hY : S Y) (hZ : S Z) : S (K P Q Y Z) :=
    (((hN P _ hP (hR Q Y Z hQ hY hZ)).sub_section
      (hR _ Y Z (hN P Q hP hQ) hY hZ)).sub_section
      (hR Q _ Z hQ (hN P Y hP hY) hZ)).sub_section
      (hR Q Y _ hQ hY (hN P Z hP hZ))
  have hainv (i j : Fin n) : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun y => a y i j) e.baseSet := by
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
  intro z hz A B C hA hB hC
  let x := c.symm z
  have hx : x ∈ e.baseSet := by
    simpa only [e, TangentBundle.trivializationAt_baseSet] using c.map_target hz
  let da := fun i j => mvfderiv (𝓡 n) (fun y => a y i j) x (E i x)
  have hmd (Y : (y : M) → TangentSpace (𝓡 n) y) (hY : S Y) :
      MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) (T% Y) x :=
    (hY.contMDiffAt (e.open_baseSet.mem_nhds hx)).mdifferentiableAt (by simp)
  have lC (f : M → ℝ) (hf : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ f e.baseSet)
      (i : Fin n) : mvfderiv (𝓡 n) f x (E i x) =
      fderiv ℝ (fun w => f (c.symm w)) z (EuclideanSpace.single i 1) := by
    have hcs : MDifferentiableAt 𝓘(ℝ, V) (𝓡 n) c.symm z :=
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
      have hff : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) f (c.symm z) :=
        (hf.contMDiffAt (e.open_baseSet.mem_nhds hx)).mdifferentiableAt (by simp)
      rw [mvfderiv_comp_apply z hff hcs (EuclideanSpace.single i 1), ← he]
      rfl
    exact (congrArg (mvfderiv (𝓡 n) f x) hframe).trans hfd.symm
  have hda (i j : Fin n) : da i j =
      -(∑ p, (Gamma x i p i * a x p j + Gamma x i p j * a x i p)) := by
    rw [show da i j = fderiv ℝ (fun w => a (c.symm w) i j) z
      (EuclideanSpace.single i 1) from lC _ (hainv i j) i]
    exact ikF D x0 z hz i i j
  have hc := D.connection.isCovariantDerivativeOn (s := univ)
  have cIV (Y : Fin n → (y : M) → TangentSpace (𝓡 n) y)
      (hY : ∀ j, MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) (T% (Y j)) x)
      (v : TangentSpace (𝓡 n) x) :
      D.connection (fun y => ∑ j, Y j y) x v = ∑ j, D.connection (Y j) x v := by
    have aux (s : Finset (Fin n)) :
        D.connection (fun y => ∑ j ∈ s, Y j y) x v = ∑ j ∈ s, D.connection (Y j) x v := by
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        change D.connection 0 x v = 0
        rw [hc.zero, zero_apply]
      | @insert j s hj ih =>
        simp only [Finset.sum_insert hj]
        change D.connection (Y j + fun y => ∑ k ∈ s, Y k y) x v = _
        rw [hc.add (hY j) (MDifferentiableAt.sum_section fun k _ => hY k), add_apply, ih]
    exact aux Finset.univ
  have hNK (i : Fin n) : N (E i) (W i A B C) x =
      ∑ j, (a x i j • N (E i) (K (E j) A B C) x + da i j • K (E j) A B C x) := by
    have has (j : Fin n) : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) (fun y => a y i j) x :=
      ((hainv i j).contMDiffAt (e.open_baseSet.mem_nhds hx)).mdifferentiableAt (by simp)
    have hks (j : Fin n) := hmd _ (hK (E j) A B C (hE j) hA hB hC)
    calc
      _ = ∑ j, D.connection ((fun y => a y i j) • K (E j) A B C) x (E i x) :=
        cIV (fun j => (fun y => a y i j) • K (E j) A B C)
          (fun j => (has j).smul_section (hks j)) (E i x)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        simpa only [N, da, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply] using
          congrArg (fun L => L (E i x)) (hc.leibniz (hks j) (has j))
  obtain ⟨T, hT⟩ := fQ7 D x
  have heval (P Q Y Z : (y : M) → TangentSpace (𝓡 n) y)
      (hP : S P) (hQ : S Q) (hY : S Y) (hZ : S Z) :
      K P Q Y Z x = T (P x) (Q x) (Y x) (Z x) :=
    (hT e.open_baseSet P Q Y Z hP hQ hY hZ hx).symm
  have hdir (i j : Fin n) : K (N (E i) (E j)) A B C x =
      ∑ p, Gamma x i j p • K (E p) A B C x := by
    have hrec : N (E i) (E j) x = ∑ p, Gamma x i j p • E p x :=
      e.eq_sum_localFrameCoeff_smul (I := 𝓡 n) (b := b) hx
    rw [heval _ _ _ _ (hN _ _ (hE i) (hE j)) hA hB hC, hrec]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    apply Finset.sum_congr rfl
    intro p _
    rw [heval _ _ _ _ (hE p) hA hB hC]
  let B0 := fun i : Fin n => ∑ j, a x i j •
    (N (E i) (K (E j) A B C) x - K (E j) (N (E i) A) B C x -
      K (E j) A (N (E i) B) C x - K (E j) A B (N (E i) C) x)
  let C0 := fun i : Fin n => ∑ j, a x i j • K (N (E i) (E j)) A B C x
  let D0 := fun i : Fin n => ∑ j, da i j • K (E j) A B C x
  let G0 := fun i : Fin n => ∑ p, Gamma x i p i • W p A B C x
  have hbase (i : Fin n) : (∑ j, a x i j • H (E i) (E j) A B C x) = B0 i - C0 i := by
    dsimp only [B0, C0]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [H]
    simp only [smul_sub]
    module
  have lzh (i : Fin n) : C0 i =
      ∑ j, (∑ p, Gamma x i p j * a x i p) • K (E j) A B C x := by
    dsimp only [C0]
    simp_rw [hdir, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro p _
    rw [mul_comm]
  have d79 (i : Fin n) : G0 i =
      ∑ j, (∑ p, Gamma x i p i * a x p j) • K (E j) A B C x := by
    dsimp only [G0, W]
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_smul]
  have hcancel (i : Fin n) : D0 i + G0 i = -C0 i := by
    rw [d79, lzh]
    dsimp only [D0]
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← add_smul, ← neg_smul]
    congr 1
    have hd := hda i j
    rw [Finset.sum_add_distrib] at hd
    linarith
  have hdiv (i : Fin n) :
      N (E i) (W i A B C) x - W i (N (E i) A) B C x -
        W i A (N (E i) B) C x - W i A B (N (E i) C) x +
        (∑ p, Gamma x i p i • W p A B C x) = B0 i + D0 i + G0 i := by
    rw [hNK]
    dsimp only [W, B0, D0, G0]
    simp only [Finset.sum_add_distrib, smul_sub, Finset.sum_sub_distrib]
    module
  change (∑ i, ∑ j, a x i j • H (E i) (E j) A B C x) =
    ∑ i, (N (E i) (W i A B C) x - W i (N (E i) A) B C x -
      W i A (N (E i) B) C x - W i A B (N (E i) C) x +
      ∑ p, Gamma x i p i • W p A B C x)
  apply Finset.sum_congr rfl
  intro i _
  rw [hbase, hdiv, add_assoc, hcancel]
  module
end PoincareMT.bY.Local
end
section
noncomputable section
open Set Bundle Filter
open scoped Manifold ContDiff Topology InnerProductSpace BigOperators
open Poincare.aPh
universe u
namespace PoincareMT.bY.Frame
variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {a b : ℝ}
local instance (x : M) : FiniteDimensional ℝ (TangentSpace (𝓡 3) x) := by
  unfold TangentSpace
  infer_instance
theorem p3e
    (F : bY 3 M (Ico a b)) {O : Set M} {t : ℝ} {x : M}
    (ht : t ∈ Ico a b) (hx : x ∈ O)
    (X Y : (p : ℝ × M) → TangentSpace (𝓡 3) p.2)
    (hX : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod (𝓡 3))
      ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun p => TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) p.2 (X p))
      (Ico a b ×ˢ O) (t, x))
    (hY : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod (𝓡 3))
      ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun p => TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) p.2 (Y p))
      (Ico a b ×ˢ O) (t, x)) :
    ContMDiffWithinAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      (fun p => (F.connection p.1).e4 p.2 (X p) (Y p))
      (Ico a b ×ˢ O) (t, x) := by
  have hsub : Ico a b ×ˢ O ⊆ Ico a b ×ˢ (univ : Set M) :=
    prod_mono Subset.rfl (subset_univ O)
  have hR := ((ij4 F) (t, x)
    ⟨ht, mem_univ _⟩).mono hsub
  have hG := (F.smooth (t, x) ⟨ht, mem_univ _⟩).mono hsub
  have h := hG.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := fun _ : M => ℝ)
    (hR.clm_bundle_apply hX) hY
  apply (contMDiffWithinAt_totalSpace.mp h).2.congr_of_eventuallyEq_of_mem
    (hx := show (t, x) ∈ Ico a b ×ˢ O from ⟨ht, hx⟩)
  filter_upwards [self_mem_nhdsWithin] with p hp
  rw [lGq, lGp F p.2 hp.1]
  rfl
end PoincareMT.bY.Frame
end
end
section
noncomputable section
open Set Bundle
open scoped Manifold ContDiff Topology BigOperators
universe u
namespace PoincareMT.bY.Frame
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {a b : ℝ}
def dew (F : bY n M (Ico a b)) (t : ℝ)
    {k : ℕ} (T : r6 n M k) : r6 n M k :=
  fun x v => T x (fun i => anK F t x (v i))
def j1D (F : bY n M (Ico a b)) {t : ℝ}
    (ht : t ∈ Ico a b) {k : ℕ} (T : r6 n M k) :
    r6 n M (k + 1) :=
  fun x v =>
    mvfderiv (𝓡 n)
      (fun y => T y (fun i =>
        FiberBundle.extend (EuclideanSpace ℝ (Fin n)) (v i.succ) y)) x (v 0) -
      ∑ i, T x (Function.update (fun j => v j.succ) i
        (mhB F ht
          (FiberBundle.extend (EuclideanSpace ℝ (Fin n)) (v i.succ)) x (v 0)))
theorem yVn
    (F : bY n M (Ico a b)) {t : ℝ} (ht : t ∈ Ico a b)
    {k : ℕ} {T : r6 n M k}
    (hT : vX T) (x : M)
    (u : TangentSpace (𝓡 n) x) (v : Fin k → TangentSpace (𝓡 n) x) :
    j1D F ht (dew F t T) x (Fin.cons u v) =
      (F.connection t).j7 T x
        (Fin.cons u (fun i => anK F t x (v i))) := by
  let Y := fun i y => anK F t y
    (FiberBundle.extend (EuclideanSpace ℝ (Fin n)) (v i) y)
  have hY (i : Fin k) : MDifferentiableAt (𝓡 n) ((𝓡 n).prod (𝓡 n))
      (T% (Y i)) x :=
    ((mhz F ht x).mdifferentiableAt (by simp)).clm_bundle_apply
      (FiberBundle.mdifferentiableAt_extend (𝓡 n) (EuclideanSpace ℝ (Fin n)) (v i))
  have h := (F.connection t).ceT hT Y x hY u
  simp only [Y, FiberBundle.extend_apply_self] at h
  rw [h]
  simp only [j1D, dew,
    Fin.cons_zero, Fin.cons_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  ext j
  by_cases hji : j = i
  · subst j
    simp only [Function.update_self, qa0]
    rw [← jLI F t x]
    exact ContinuousLinearEquiv.apply_symm_apply _ _
  · simp only [Function.update_of_ne hji]
def mhC (F : bY n M (Ico a b)) {t : ℝ}
    (ht : t ∈ Ico a b) {k : ℕ} (S : r6 n M (k + 1)) :
    r6 n M (k + 2) :=
  fun x v =>
    let X := FiberBundle.extend (EuclideanSpace ℝ (Fin n)) (v 1)
    let Y := fun i : Fin k => FiberBundle.extend (EuclideanSpace ℝ (Fin n)) (v i.succ.succ)
    mvfderiv (𝓡 n) (fun y => S y (Fin.cons (X y) (fun i => Y i y))) x (v 0) -
      S x (Fin.cons ((F.connection t).connection X x (v 0)) (fun i => v i.succ.succ)) -
      ∑ i, S x (Fin.cons (v 1) (Function.update (fun j => v j.succ.succ) i
        (mhB F ht (Y i) x (v 0))))
theorem yVo
    (F : bY n M (Ico a b)) {t : ℝ} (ht : t ∈ Ico a b)
    {k : ℕ} {T : r6 n M k}
    (hT : vX T) (x : M)
    (u w : TangentSpace (𝓡 n) x) (v : Fin k → TangentSpace (𝓡 n) x) :
    mhC F ht
        (j1D F ht (dew F t T)) x
        (Fin.cons u (Fin.cons w v)) =
      (F.connection t).j7
        ((F.connection t).j7 T) x
        (Fin.cons u (Fin.cons w (fun i => anK F t x (v i)))) := by
  let X := FiberBundle.extend (EuclideanSpace ℝ (Fin n)) w
  let Y := fun i y => anK F t y
    (FiberBundle.extend (EuclideanSpace ℝ (Fin n)) (v i) y)
  let Y' : Fin (k + 1) → (y : M) → TangentSpace (𝓡 n) y :=
    fun i => Fin.cases X (fun j => Y j) i
  have hY (i : Fin k) : MDifferentiableAt (𝓡 n) ((𝓡 n).prod (𝓡 n))
      (T% (Y i)) x :=
    ((mhz F ht x).mdifferentiableAt (by simp)).clm_bundle_apply
      (FiberBundle.mdifferentiableAt_extend (𝓡 n) (EuclideanSpace ℝ (Fin n)) (v i))
  have aKL (i : Fin (k + 1)) : MDifferentiableAt (𝓡 n) ((𝓡 n).prod (𝓡 n))
      (T% (Y' i)) x := by
    cases i using Fin.cases with
    | zero => exact FiberBundle.mdifferentiableAt_extend (𝓡 n) (EuclideanSpace ℝ (Fin n)) w
    | succ i => exact hY i
  have h := (F.connection t).ceT
    ((F.connection t).a3P hT) Y' x aKL u
  have hcons (y : M) : (fun i => Y' i y) =
      Fin.cons (X y) (fun i => Y i y) := by
    ext i
    cases i using Fin.cases <;> rfl
  simp only [hcons, X, Y, FiberBundle.extend_apply_self] at h
  rw [h]
  simp only [mhC, Fin.cons_zero, Fin.cons_succ,
    yVn F ht hT, Fin.sum_univ_succ,
    Fin.update_cons_zero, ← Fin.cons_update]
  rw [sub_add_eq_sub_sub]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  congr 2
  ext j
  by_cases hji : j = i
  · subst j
    simp only [Function.update_self, qa0]
    rw [← jLI F t x]
    exact ContinuousLinearEquiv.apply_symm_apply _ _
  · simp only [Function.update_of_ne hji]
def gL2 (F : bY n M (Ico a b)) {t : ℝ}
    (ht : t ∈ Ico a b) {k : ℕ} (T : r6 n M k) :
    r6 n M k :=
  fun x v => ∑ i, mhC F ht (j1D F ht T) x
    (Fin.cons ((F.metric t).orthonormalBasis x i)
      (Fin.cons ((F.metric t).orthonormalBasis x i) v))
theorem j1C
    (F : bY n M (Ico a b)) {t : ℝ} (ht : t ∈ Ico a b)
    {k : ℕ} {T : r6 n M k}
    (hT : vX T) :
    gL2 F ht (dew F t T) =
      dew F t ((F.connection t).agS T) := by
  funext x v
  simp only [gL2, dew,
    aO.agS, aO.aaC]
  apply Finset.sum_congr rfl
  intro i _
  exact yVo F ht hT x _ _ v
theorem yVc
    (hC : kD.{u}) (F : bY n M (Ico a b))
    {t : ℝ} (ht : t ∈ Ioo a b) (x : M)
    (u v w z : TangentSpace (𝓡 n) x) :
    HasDerivAt
      (fun s => (F.connection s).jW x
        (anK F s x u) (anK F s x v)
        (anK F s x w) (anK F s x z))
      (gL2 F ⟨ht.1.le, ht.2⟩
          (dew F t (F.connection t).wX) x
          ![u, v, w, z] +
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
  have hsmooth : vX (F.connection t).wX :=
    (hC.acO n M (F.metric t) (F.connection t)).1
  have h := yVg hC F ht x u v w z
  have hl := congrFun (j1C F ⟨ht.1.le, ht.2⟩ hsmooth) x
  have hl' := congrFun hl ![u, v, w, z]
  simp only [dew] at hl'
  have aWX : (fun i => anK F t x (![u, v, w, z] i)) =
      ![anK F t x u, anK F t x v,
        anK F t x w, anK F t x z] := by
    ext i
    fin_cases i <;> rfl
  have hl'' : gL2 F ⟨ht.1.le, ht.2⟩
      (dew F t (F.connection t).wX) x ![u, v, w, z] =
      (F.connection t).agS (F.connection t).wX x
        ![anK F t x u, anK F t x v,
          anK F t x w, anK F t x z] := by
    rw [hl', aWX]
  rw [← hl''] at h
  exact h
end PoincareMT.bY.Frame
end
end
section
open scoped Manifold ContDiff Bundle InnerProductSpace
open Poincare.aPh
namespace PoincareMT.aO
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
local instance (x : M) : FiniteDimensional ℝ (TangentSpace (𝓡 3) x) := by
  unfold TangentSpace
  infer_instance
omit [T2Space M] in
private theorem cCN (x : M) : Module.finrank ℝ (TangentSpace (𝓡 3) x) = 3 := by
  rw [VectorBundle.finrank_eq ℝ (EuclideanSpace ℝ (Fin 3)), finrank_euclideanSpace]
  simp
theorem yUK
    (D : aO g) (p : M) {t : ℝ} (ht : 0 ≤ t) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∀ (T : (x : M) → aei (TangentSpace (𝓡 3) x) 2)
      (hT : vX (fun x v => T x v))
      (q : aei (TangentSpace (𝓡 3) p) 2 ×
        aei (TangentSpace (𝓡 3) p) 2),
      q ∈ Poincare.acI.bV7 (ba8 (cCN p) t) →
      ⟪q.2, T p - q.1⟫_ℝ = Metric.infDist (T p) (ba8 (cCN p) t) →
      IsLocalMax (fun x => Metric.infDist (T x) (ba8 (cCN x) t)) p →
      ⟪q.2, D.dOl hT p⟫_ℝ ≤ 0 := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro T hT q hq aaD hmax
  obtain ⟨r, Y, hr, hrU, hY, oC, hpar, P, hP, kS⟩ :=
    D.odk p
  exact kS 2 T (fun x => ba8 (cCN x) t)
    hT (qaR _ ht) (qaP _ ht)
    (qaQ _ ht)
    (fun x => mht _ _ (P x) ht) q hq aaD hmax
end PoincareMT.aO
end
section
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
local instance afpn : NormedAddCommGroup (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afpo : NormedSpace ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance afpp :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afpq :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
theorem dGe {I : Set ℝ} (x : M) (α : ℝ → M)
    (hα : ContMDiffOn (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α I)
    (hsrc : MapsTo α I (chartAt (EuclideanSpace ℝ (Fin n)) x).source) :
    ContDiffOn ℝ ∞ ((extChartAt (𝓡 n) x) ∘ α) I := by
  apply ContMDiffOn.contDiffOn
  apply (contMDiffOn_extChartAt (I := 𝓡 n) (x := x)).comp hα
  intro r hr
  simpa only [mem_preimage, extChartAt_source] using hsrc hr
noncomputable def cKy {I : Set ℝ} (hI : IsOpen I)
    (x : M) (α : ℝ → M) (hα : ContMDiffOn (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α I)
    (hsrc : MapsTo α I (chartAt (EuclideanSpace ℝ (Fin n)) x).source) :
    agB I α (acy (n := n) α I) := by
  let e := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) x
  let u := (extChartAt (𝓡 n) x) ∘ α
  have hu : ContDiffOn ℝ ∞ u I := dGe x α hα hsrc
  have hq : ContDiffOn ℝ ∞ (deriv u) I := hu.deriv_of_isOpen hI (by simp)
  refine gL9 e (deriv u) hI Subset.rfl hsrc hq.contMDiffOn ?_
  intro s hs
  change e.symm (α s) (deriv ((extChartAt (𝓡 n) x) ∘ α) s) = _
  rw [← e.symmL_apply (R := ℝ) (hsrc hs), dGf (hsrc hs)
    (((hα s hs).contMDiffAt (hI.mem_nhds hs)).mdifferentiableAt (by simp)),
    e.symmL_continuousLinearMapAt (hsrc hs)]
  simp only [acy, jV, mfderivWithin_of_mem_nhds (hI.mem_nhds hs)]
theorem iDZ {I : Set ℝ} (hI : IsOpen I)
    (x : M) (α : ℝ → M) (hα : ContMDiffOn (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α I)
    (hsrc : MapsTo α I (chartAt (EuclideanSpace ℝ (Fin n)) x).source)
    (s : ℝ) {y : M} (hy : y ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x).source) :
    (cKy hI x α hα hsrc).extension s y =
      oX x (deriv ((extChartAt (𝓡 n) x) ∘ α) s) y := by
  exact (Bundle.Trivialization.symmL_apply (R := ℝ)
    (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) x) hy _).symm
theorem yV4 {I : Set ℝ} (hI : IsOpen I)
    (x : M) (α : ℝ → M) (hα : ContMDiffOn (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α I)
    (hsrc : MapsTo α I (chartAt (EuclideanSpace ℝ (Fin n)) x).source)
    {s : ℝ} (hs : s ∈ I) {y : M}
    (hy : y ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x).source) :
    deriv (fun r ↦ (cKy hI x α hα hsrc).extension r y) s =
      oX x (deriv (deriv ((extChartAt (𝓡 n) x) ∘ α)) s) y := by
  let : NormedAddCommGroup (TangentSpace (𝓡 n) y) :=
    inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℝ (Fin n)))
  let : NormedSpace ℝ (TangentSpace (𝓡 n) y) :=
    inferInstanceAs (NormedSpace ℝ (EuclideanSpace ℝ (Fin n)))
  let e := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) x
  let u := (extChartAt (𝓡 n) x) ∘ α
  have hu : ContDiffOn ℝ ∞ u I := dGe x α hα hsrc
  have hq : ContDiffOn ℝ ∞ (deriv u) I := hu.deriv_of_isOpen hI (by simp)
  have hqd := ((hq s hs).contDiffAt (hI.mem_nhds hs)).differentiableAt (by simp)
  have heq : (fun r ↦ (cKy hI x α hα hsrc).extension r y) =
      fun r ↦ e.symmL ℝ y (deriv u r) :=
    funext (fun r ↦ iDZ hI x α hα hsrc r hy)
  rw [heq]
  exact ((e.symmL ℝ y).hasFDerivAt.comp_hasDerivAt s hqd.hasDerivAt).deriv
theorem qbj {J I : Set ℝ} (F : bY n M J)
    (time : ℝ → ℝ) (hI : IsOpen I)
    (x : M) (α : ℝ → M) (hα : ContMDiffOn (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α I)
    (hsrc : MapsTo α I (chartAt (EuclideanSpace ℝ (Fin n)) x).source)
    {s : ℝ} (hs : s ∈ I) :
    ajM F time α (acy (n := n) α I) I
      (cKy hI x α hα hsrc) s =
      oX x (deriv (deriv ((extChartAt (𝓡 n) x) ∘ α)) s) (α s) +
        (F.connection (time s)).connection
          (oX x (deriv ((extChartAt (𝓡 n) x) ∘ α) s)) (α s)
          (oX x (deriv ((extChartAt (𝓡 n) x) ∘ α) s) (α s)) := by
  let E := cKy hI x α hα hsrc
  let q := deriv ((extChartAt (𝓡 n) x) ∘ α)
  have heq : E.extension s =ᶠ[𝓝 (α s)] oX x (q s) := by
    filter_upwards [(chartAt (EuclideanSpace ℝ (Fin n)) x).open_source.mem_nhds (hsrc hs)]
      with y hy
    exact iDZ hI x α hα hsrc s hy
  have hE := (deA E (E.arY s hs)).mdifferentiableAt
    (by simp)
  have hframe := ((aXO x (q s) (α s) (hsrc hs)).contMDiffAt
    ((chartAt (EuclideanSpace ℝ (Fin n)) x).open_source.mem_nhds (hsrc hs))).mdifferentiableAt
      (by simp)
  have hcov := (F.connection (time s)).connection.isCovariantDerivativeOn.congr_of_eventuallyEq
    hE hframe univ_mem heq
  have abx : acy (n := n) α I s = oX x (q s) (α s) :=
    (E.agrees s hs).symm.trans (iDZ hI x α hα hsrc s (hsrc hs))
  unfold ajM
  rw [yV4 hI x α hα hsrc hs (hsrc hs), hcov, abx]
set_option maxHeartbeats 800000 in
theorem mhM {J I : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T : ℝ) (hI : IsOpen I)
    (x : M) (α : ℝ → M) (hα : ContMDiffOn (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α I)
    (hsrc : MapsTo α I (chartAt (EuclideanSpace ℝ (Fin n)) x).source)
    {s : ℝ} (hs : s ∈ I) (ht : T - s ^ 2 ∈ interior J)
    (boN :
      HasDerivAt (fun r ↦ aPc
        (ac9 F T x (r, extChartAt (𝓡 n) x (α r)))
        (deriv ((extChartAt (𝓡 n) x) ∘ α) r))
        (aQC
          (aAB (ac9 F T x) (s, extChartAt (𝓡 n) x (α s)))
          (aAB (ay9 F T x) (s, extChartAt (𝓡 n) x (α s)))
          (deriv ((extChartAt (𝓡 n) x) ∘ α) s)) s) :
    aTN F T α I (cKy hI x α hα hsrc) s := by
  let u := (extChartAt (𝓡 n) x) ∘ α
  let q := deriv u
  let E := cKy hI x α hα hsrc
  have hu : ContDiffOn ℝ ∞ u I := dGe x α hα hsrc
  have hq : ContDiffOn ℝ ∞ q I := hu.deriv_of_isOpen hI (by simp)
  have hud := ((hu s hs).contDiffAt (hI.mem_nhds hs)).differentiableAt (by simp)
  have hqd := ((hq s hs).contDiffAt (hI.mem_nhds hs)).differentiableAt (by simp)
  intro W
  let z := (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) x).continuousLinearMapAt
    ℝ (α s) W
  have hW : oX x z (α s) = W :=
    Bundle.Trivialization.symmL_continuousLinearMapAt
      (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) x) (hsrc hs) W
  have hpair : HasDerivAt (fun r ↦ ac9 F T x (r, u r) (q r) z)
      (aAB (ac9 F T x) (s, u s) z (q s) (q s) / 2 +
        aAB (ay9 F T x) (s, u s) z) s := by
    simpa only [u, q, Function.comp_def, innerSL_apply_apply,
      dbM, dbN]
      using ((innerSL ℝ z).hasFDerivAt.comp_hasDerivAt s boN)
  have d7 := yV5 F T (hsrc hs) ht hud.hasDerivAt
    hqd.hasDerivAt (rfl : u s = extChartAt (𝓡 n) x (α s)) z
  have hscalar := d7.unique hpair
  have abx : acy (n := n) α I s = oX x (q s) (α s) :=
    (E.agrees s hs).symm.trans (iDZ hI x α hα hsrc s (hsrc hs))
  have aQh := f1l F jo T (hsrc hs) ht z
  rw [← hW]
  unfold aUN
  rw [qbj F (fun r ↦ T - r ^ 2) hI x α hα hsrc hs, abx,
    map_add, ContinuousLinearMap.add_apply,
    ← a5H F T (hsrc hs) s,
    yV6 F T (hsrc hs) ht]
  unfold cJL
  rw [← aQh]
  dsimp only [u, q, Function.comp_apply] at hscalar ⊢
  linarith
end PoincareMT.acL
end
end
section
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
theorem f1p (H : ℝ × M → ℝ) {α : ℝ → M} {s : ℝ}
    (hH : MDifferentiableAt ((𝓘(ℝ, ℝ)).prod (𝓡 n)) (𝓘(ℝ, ℝ)) H (s, α s))
    (hα : MDifferentiableAt (𝓘(ℝ, ℝ)) (𝓡 n) α s) :
    HasDerivAt (fun r ↦ H (r, α r))
      (deriv (fun r ↦ H (r, α s)) s +
        mvfderiv (𝓡 n) (fun y ↦ H (s, y)) (α s) (jV (n := n) α s)) s := by
  have r7 := mdifferentiableAt_id.prodMk hα
  have hcomp := (hH.comp s r7).differentiableAt.hasDerivAt
  have h := mfderiv_comp_apply s hH r7 (1 : ℝ)
  rw [mfderiv_prodMk mdifferentiableAt_id hα, mfderiv_id] at h
  change mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) (fun r ↦ H (r, α r)) s 1 =
    mfderiv ((𝓘(ℝ, ℝ)).prod (𝓡 n)) (𝓘(ℝ, ℝ)) H (s, α s)
      (1, jV (n := n) α s) at h
  rw [mfderiv_prod_eq_add_apply hH] at h
  have hscalar (f : ℝ → ℝ) : mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) f s 1 = deriv f s := by
    have hf := congrArg (fun A : ℝ →L[ℝ] ℝ ↦ A 1)
      (mfderiv_eq_fderiv (𝕜 := ℝ) (f := f) (x := s))
    exact hf.trans fderiv_apply_one_eq_deriv
  dsimp only [Prod.fst, Prod.snd] at h
  rw [hscalar, hscalar] at h
  convert hcomp using 1 <;> first | rfl | exact h.symm
section Bilinear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable local instance yWr : NormedAddCommGroup (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance yWs : NormedSpace ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
noncomputable local instance yWt : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance yWu : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
theorem mhS {G : ℝ → E →L[ℝ] E →L[ℝ] ℝ}
    {v : ℝ → E} {s d : ℝ} {a : E} (w : E)
    (hG : DifferentiableAt ℝ G s) (hv : HasDerivAt v a s)
    (nT : HasDerivAt (fun r ↦ G r (v s) w) d s) :
    HasDerivAt (fun r ↦ G r (v r) w) (d + G s a w) s := by
  have h₁ := (hG.hasDerivAt.clm_apply (hasDerivAt_const s (v s))).clm_apply
    (hasDerivAt_const s w)
  have hd : deriv G s (v s) w = d := by
    simpa only [map_zero, add_zero] using h₁.unique nT
  have h₂ := (hG.hasDerivAt.clm_apply hv).clm_apply (hasDerivAt_const s w)
  simpa only [ContinuousLinearMap.add_apply, map_zero, add_zero, hd] using h₂
end Bilinear
noncomputable local instance yWv : NormedAddCommGroup (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance yWw : NormedSpace ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
noncomputable local instance yWx :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance yWy :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
theorem iD5 {I : Set ℝ} {α : ℝ → M}
    {Y : ∀ s, TangentSpace (𝓡 n) (α s)}
    (E : agB I α Y) {x y : M} {s : ℝ}
    (hy : y ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x).source)
    (hE : (s, y) ∈ E.domain) :
    ContMDiffAt ((𝓘(ℝ, ℝ)).prod (𝓡 n)) (𝓡 n) ∞
      (fun z : ℝ × M ↦
        (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) x).continuousLinearMapAt
          ℝ z.2 (E.extension z.1 z.2)) (s, y) := by
  let e := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) x
  have h := (e.contMDiffAt_iff (x₀ := (s, y)) (f := fun z : ℝ × M ↦
      Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) z.2 (E.extension z.1 z.2))
      (e.mem_source.mpr hy)).mp
    ((E.smooth _ hE).contMDiffAt (E.acq.mem_nhds hE))
  apply h.2.congr_of_eventuallyEq
  filter_upwards [continuous_snd.continuousAt (e.open_baseSet.mem_nhds hy)] with z hz
  exact e.continuousLinearMapAt_apply_of_mem ℝ hz _
set_option synthInstance.maxHeartbeats 800000 in
theorem mhT {J I : Set ℝ} (F : bY n M J)
    (T : ℝ) {α : ℝ → M} {Y : ∀ s, TangentSpace (𝓡 n) (α s)}
    (E : agB I α Y) {x y : M} {s : ℝ}
    (hy : y ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x).source)
    (hE : (s, y) ∈ E.domain) (ht : T - s ^ 2 ∈ interior J)
    (w : EuclideanSpace ℝ (Fin n)) :
    ContMDiffAt ((𝓘(ℝ, ℝ)).prod (𝓡 n)) (𝓘(ℝ, ℝ)) ∞
      (fun z : ℝ × M ↦ (F.metric (T - z.1 ^ 2)).inner z.2
        (E.extension z.1 z.2) (oX x w z.2)) (s, y) := by
  have hmap : ContMDiffAt ((𝓘(ℝ, ℝ)).prod (𝓡 n))
      ((𝓘(ℝ, ℝ)).prod (𝓡 n)) ∞
      (fun z : ℝ × M ↦ (T - z.1 ^ 2, z.2)) (s, y) :=
    (contMDiffAt_const.sub (contMDiffAt_fst.pow 2)).prodMk contMDiffAt_snd
  have d7 := ((F.smooth (T - s ^ 2, y) ⟨interior_subset ht, mem_univ y⟩).contMDiffAt
    (prod_mem_nhds (mem_interior_iff_mem_nhds.mp ht) univ_mem)).comp (s, y) hmap
  have aaL := (E.smooth (s, y) hE).contMDiffAt (E.acq.mem_nhds hE)
  have hframe : ContMDiffAt ((𝓘(ℝ, ℝ)).prod (𝓡 n)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun z : ℝ × M ↦ Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) z.2
        (oX x w z.2)) (s, y) :=
    ((aXO x w y hy).contMDiffAt
      ((chartAt (EuclideanSpace ℝ (Fin n)) x).open_source.mem_nhds hy)).comp (s, y)
        contMDiffAt_snd
  have h : ContMDiffAt ((𝓘(ℝ, ℝ)).prod (𝓡 n)) ((𝓡 n).prod (𝓘(ℝ, ℝ))) ∞
      (fun z : ℝ × M ↦ Bundle.TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) z.2
        ((F.metric (T - z.1 ^ 2)).inner z.2
          (E.extension z.1 z.2) (oX x w z.2))) (s, y) := by
    apply ContMDiffAt.clm_bundle_apply₂
      (F₁ := EuclideanSpace ℝ (Fin n)) (F₂ := EuclideanSpace ℝ (Fin n))
    · exact d7
    · exact aaL
    · exact hframe
  simpa only [Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.trivialization_apply]
    using (Bundle.contMDiffAt_totalSpace.mp h).2
theorem mhU {J I : Set ℝ} (F : bY n M J)
    (T : ℝ) {α : ℝ → M} {Y : ∀ s, TangentSpace (𝓡 n) (α s)}
    (E : agB I α Y) {x y : M} {s : ℝ}
    (hy : y ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x).source)
    (hE : (s, y) ∈ E.domain) (ht : T - s ^ 2 ∈ interior J)
    (w : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun r ↦ (F.metric (T - r ^ 2)).inner y
        (E.extension r y) (oX x w y))
      (4 * s * (F.connection (T - s ^ 2)).e4 y (E.extension s y) (oX x w y) +
        (F.metric (T - s ^ 2)).inner y
          (deriv (fun r ↦ E.extension r y) s) (oX x w y)) s := by
  let : NormedAddCommGroup (TangentSpace (𝓡 n) y) :=
    inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℝ (Fin n)))
  let : NormedSpace ℝ (TangentSpace (𝓡 n) y) :=
    inferInstanceAs (NormedSpace ℝ (EuclideanSpace ℝ (Fin n)))
  let e := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) x
  let v := fun r ↦ e.continuousLinearMapAt ℝ y (E.extension r y)
  let a := e.continuousLinearMapAt ℝ y (deriv (fun r ↦ E.extension r y) s)
  have hv : HasDerivAt v a s := (e.continuousLinearMapAt ℝ y).hasFDerivAt.comp_hasDerivAt s
    (dVR E hE).hasDerivAt
  have hy' : y ∈ (extChartAt (𝓡 n) x).source := by simpa only [extChartAt_source] using hy
  have hdom : (s, extChartAt (𝓡 n) x y) ∈ aVU F T x :=
    ⟨ht, (extChartAt (𝓡 n) x).map_source hy'⟩
  have hG : DifferentiableAt ℝ (ac9 F T x) (s, extChartAt (𝓡 n) x y) :=
    (((bhO F T x) _ hdom).contDiffAt
      ((aTO F T x).mem_nhds hdom)).differentiableAt (by simp)
  have hGt := hG.comp (f := fun r : ℝ ↦ (r, extChartAt (𝓡 n) x y)) s
    (differentiableAt_id.prodMk (differentiableAt_const _))
  have nT := gMc F T hy ht (v s) w
  have h := mhS w hGt hv nT
  have heq (r : ℝ) : oX x (v r) y = E.extension r y :=
    e.symmL_continuousLinearMapAt hy _
  have hea : oX x a y = deriv (fun r ↦ E.extension r y) s :=
    e.symmL_continuousLinearMapAt hy _
  simpa only [Function.comp_apply, a5H F T hy, heq, hea] using h
theorem mhV (g : RiemannianMetric n M) (D : aO g)
    {x y : M} (hy : y ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x).source)
    (v w : EuclideanSpace ℝ (Fin n)) :
    g.inner y (oX x v y) (D.connection (oX x w) y (oX x v y)) =
      mvfderiv (𝓡 n) (fun p ↦ g.inner p (oX x v p) (oX x v p)) y
        (oX x w y) / 2 := by
  letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hdiff (z : EuclideanSpace ℝ (Fin n)) :=
    ((aXO x z y hy).contMDiffAt
      ((chartAt (EuclideanSpace ℝ (Fin n)) x).open_source.mem_nhds hy)).mdifferentiableAt
        (by simp)
  have mD : D.connection (oX x w) y (oX x v y) =
      D.connection (oX x v) y (oX x w y) := by
    have h := D.connection.torsion_eq_zero_iff.mp D.aTg (hdiff v) (hdiff w)
    rw [dbP hy v w] at h
    exact sub_eq_zero.mp h
  have h := D.a7t.mvfderiv_inner_eq (oX x w) (hdiff v) (hdiff v)
  change mvfderiv (𝓡 n) (fun p ↦ g.inner p (oX x v p) (oX x v p)) y
      (oX x w y) =
      g.inner y (D.connection (oX x v) y (oX x w y)) (oX x v y) +
      g.inner y (oX x v y) (D.connection (oX x v) y (oX x w y)) at h
  rw [g.symm y (D.connection (oX x v) y (oX x w y)) (oX x v y)] at h
  rw [mD]
  linarith
set_option maxHeartbeats 800000 in
theorem iD6 {J I : Set ℝ} (F : bY n M J)
    (T : ℝ) (hI : IsOpen I) {α : ℝ → M}
    (E : agB I α (acy (n := n) α I))
    {x : M} {s : ℝ} (hs : s ∈ I)
    (hy : α s ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x).source)
    (hα : MDifferentiableAt (𝓘(ℝ, ℝ)) (𝓡 n) α s)
    (ht : T - s ^ 2 ∈ interior J) (w : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun r ↦ (F.metric (T - r ^ 2)).inner (α r)
        (E.extension r (α r)) (oX x w (α r)))
      ((F.metric (T - s ^ 2)).inner (α s)
          (ajM F (fun r ↦ T - r ^ 2) α
            (acy (n := n) α I) I E s) (oX x w (α s)) +
        4 * s * (F.connection (T - s ^ 2)).e4 (α s)
          (acy (n := n) α I s) (oX x w (α s)) +
        aAB (ac9 F T x) (s, extChartAt (𝓡 n) x (α s))
          w (deriv ((extChartAt (𝓡 n) x) ∘ α) s)
            (deriv ((extChartAt (𝓡 n) x) ∘ α) s) / 2) s := by
  let g := F.metric (T - s ^ 2)
  let D := F.connection (T - s ^ 2)
  letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let v := deriv ((extChartAt (𝓡 n) x) ∘ α) s
  have abx : oX x v (α s) = acy (n := n) α I s := by
    rw [show acy (n := n) α I s = jV (n := n) α s by
      simp only [acy, jV, mfderivWithin_of_mem_nhds (hI.mem_nhds hs)]]
    unfold v oX
    rw [dGf hy hα]
    exact Bundle.Trivialization.symmL_continuousLinearMapAt
      (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) x) hy _
  have dkS : jV (n := n) α s = oX x v (α s) := by
    rw [abx]
    simp only [acy, jV, mfderivWithin_of_mem_nhds (hI.mem_nhds hs)]
  have hE := (deA E (E.arY s hs)).mdifferentiableAt
    (by simp)
  have hw := ((aXO x w (α s) hy).contMDiffAt
    ((chartAt (EuclideanSpace ℝ (Fin n)) x).open_source.mem_nhds hy)).mdifferentiableAt
      (by simp)
  have oD := D.a7t.mvfderiv_inner_eq (oX x v) hE hw
  change mvfderiv (𝓡 n) (fun y ↦ g.inner y (E.extension s y) (oX x w y)) (α s)
      (oX x v (α s)) =
      g.inner (α s) (D.connection (E.extension s) (α s) (oX x v (α s)))
        (oX x w (α s)) +
      g.inner (α s) (E.extension s (α s))
        (D.connection (oX x w) (α s) (oX x v (α s))) at oD
  rw [E.agrees s hs, ← abx, mhV g D hy v w,
    ← fpQ F T hy ht w v v] at oD
  have htime := mhU F T E hy (E.arY s hs) ht w
  have h := f1p _
    ((mhT F T E hy (E.arY s hs) ht w).mdifferentiableAt
      (by simp)) hα
  rw [htime.deriv, dkS, oD, E.agrees s hs, abx] at h
  convert h using 1
  unfold ajM
  simp only [map_add, ContinuousLinearMap.add_apply]
  ring
set_option maxHeartbeats 1000000 in
theorem qbz {J I : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T : ℝ) (hI : IsOpen I)
    (x : M) (α : ℝ → M) (hα : ContMDiffOn (𝓘(ℝ, ℝ)) (𝓡 n) 1 α I)
    (hsrc : MapsTo α I (chartAt (EuclideanSpace ℝ (Fin n)) x).source)
    (E : agB I α (acy (n := n) α I))
    {s : ℝ} (hs : s ∈ I) (ht : T - s ^ 2 ∈ interior J)
    (atM : aTN F T α I E s) :
    HasDerivAt (fun r ↦ aPc
        (ac9 F T x (r, extChartAt (𝓡 n) x (α r)))
        (deriv ((extChartAt (𝓡 n) x) ∘ α) r))
      (aQC
        (aAB (ac9 F T x) (s, extChartAt (𝓡 n) x (α s)))
        (aAB (ay9 F T x) (s, extChartAt (𝓡 n) x (α s)))
        (deriv ((extChartAt (𝓡 n) x) ∘ α) s)) s := by
  let e := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) x
  let u := (extChartAt (𝓡 n) x) ∘ α
  let q := deriv u
  let c := fun r ↦ e.continuousLinearMapAt ℝ (α r) (E.extension r (α r))
  let G := fun r ↦ ac9 F T x (r, u r)
  let P := fun r ↦ aPc (G r) (q r)
  let Q := aQC (aAB (ac9 F T x) (s, u s))
    (aAB (ay9 F T x) (s, u s)) (q s)
  have hαd (r : ℝ) (hr : r ∈ I) : MDifferentiableAt (𝓘(ℝ, ℝ)) (𝓡 n) α r :=
    ((hα r hr).contMDiffAt (hI.mem_nhds hr)).mdifferentiableAt one_ne_zero
  have hud : DifferentiableAt ℝ u s :=
    (((contMDiffAt_extChartAt' (I := 𝓡 n) (n := ∞) (hsrc hs)).mdifferentiableAt
      (by simp)).comp s (hαd s hs)).differentiableAt
  have hq (r : ℝ) (hr : r ∈ I) : q r = c r := by
    dsimp only [q, u, c]
    rw [E.agrees r hr]
    simp only [acy, mfderivWithin_of_mem_nhds (hI.mem_nhds hr)]
    exact dGf (hsrc hr) (hαd r hr)
  have jU := (iD5 E (hsrc hs)
    (E.arY s hs)).mdifferentiableAt (by simp)
  have hcd : DifferentiableAt ℝ c s := by
    have h := jU.comp (f := fun r : ℝ ↦ (r, α r)) s
      (mdifferentiableAt_id.prodMk (hαd s hs))
    exact h.differentiableAt
  have hdom : (s, u s) ∈ aVU F T x := by
    refine ⟨ht, (extChartAt (𝓡 n) x).map_source ?_⟩
    simpa only [extChartAt_source] using hsrc hs
  have cth : DifferentiableAt ℝ (ac9 F T x) (s, u s) :=
    (((bhO F T x) _ hdom).contDiffAt
      ((aTO F T x).mem_nhds hdom)).differentiableAt (by simp)
  have hGd : DifferentiableAt ℝ G s := by
    have h := cth.comp (f := fun r : ℝ ↦ (r, u r)) s
      (differentiableAt_id.prodMk hud)
    exact h
  have hPc : DifferentiableAt ℝ (fun r ↦ aPc (G r) (c r)) s :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearEquiv.differentiableAt.comp
      s (hGd.clm_apply hcd)
  have hPd : DifferentiableAt ℝ P s := hPc.congr_of_eventuallyEq (by
    filter_upwards [hI.mem_nhds hs] with r hr
    exact congrArg (aPc (G r)) (hq r hr))
  have hderiv : deriv P s = Q := by
    apply ext_inner_left ℝ
    intro w
    have hpair := (innerSL ℝ w).hasFDerivAt.comp_hasDerivAt s hPd.hasDerivAt
    have r7 := iD6 F T hI E hs (hsrc hs)
      (hαd s hs) ht w
    have iJ : (fun r ↦ inner ℝ w (P r)) =ᶠ[𝓝 s]
        (fun r ↦ (F.metric (T - r ^ 2)).inner (α r)
          (E.extension r (α r)) (oX x w (α r))) := by
      filter_upwards [hI.mem_nhds hs] with r hr
      dsimp only [P, G, u, Function.comp_apply]
      rw [dbM, a5H F T (hsrc hr), hq r hr]
      dsimp only [c, oX]
      rw [e.symmL_continuousLinearMapAt (hsrc hr)]
    have hQ : (F.metric (T - s ^ 2)).inner (α s)
          (ajM F (fun r ↦ T - r ^ 2) α
            (acy (n := n) α I) I E s) (oX x w (α s)) +
        4 * s * (F.connection (T - s ^ 2)).e4 (α s)
          (acy (n := n) α I s) (oX x w (α s)) +
        aAB (ac9 F T x) (s, u s) w (q s) (q s) / 2 =
        inner ℝ w Q := by
      have heq := atM (oX x w (α s))
      change aUN F T α I E s (oX x w (α s)) = 0 at heq
      unfold aUN cJL at heq
      dsimp only [Q, u, Function.comp_apply]
      rw [dbN, f1l F jo T (hsrc hs) ht]
      linarith
    change HasDerivAt _
      ((F.metric (T - s ^ 2)).inner (α s)
          (ajM F (fun r ↦ T - r ^ 2) α
            (acy (n := n) α I) I E s) (oX x w (α s)) +
        4 * s * (F.connection (T - s ^ 2)).e4 (α s)
          (acy (n := n) α I s) (oX x w (α s)) +
        aAB (ac9 F T x) (s, u s) w (q s) (q s) / 2) s at r7
    rw [hQ] at r7
    exact hpair.unique (r7.congr_of_eventuallyEq iJ)
  have h := hPd.hasDerivAt
  rw [hderiv] at h
  exact h
end PoincareMT.acL
end
end
section
open MeasureTheory Set Filter Topology
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [ed5 : TopologicalSpace M]
  [ed6 : ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [ed7 : IsManifold (𝓡 n) ∞ M]
theorem yWc {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} {p : adA F T τ₁ τ₂}
    (hp : aEx F T τ₁ τ₂ p) :
    IsLeast (cvE F T τ₁ τ₂ (p.curve τ₁) (p.curve τ₂))
      (ag4 F T τ₁ τ₂ p.curve) := by
  refine ⟨⟨p, rfl, rfl, rfl⟩, ?_⟩
  rintro L ⟨q, hqa, hqb, rfl⟩
  exact hp q hqa hqb
theorem qbr {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} (p : adA F T τ₁ τ₂) :
    ∃ γ : ℝ → M, Continuous γ ∧
      EqOn γ (aB2 p.curve) (Icc (Real.sqrt τ₁) (Real.sqrt τ₂)) := by
  let A := Real.sqrt τ₁
  let B := Real.sqrt τ₂
  have hAB : A ≤ B := Real.sqrt_le_sqrt p.ordered.le
  let f : Icc A B → M := fun s ↦ aB2 p.curve s
  have hf : Continuous f := continuousOn_iff_continuous_domRestrict.mp (cug p)
  refine ⟨f ∘ projIcc A B hAB, hf.comp continuous_projIcc, ?_⟩
  intro s hs
  simp only [Function.comp_apply, projIcc_of_mem hAB hs, f]
section Metric
variable {X : Type u} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
theorem yWd {J : Set ℝ} {F : bY n X J}
    {T a b : ℝ} (hab : a ≤ b) (x : X) {α β : ℝ → X}
    (h : EqOn α β (Icc a b)) (w : axc (EuclideanSpace ℝ (Fin n)) a b) :
    a9q F T x a b α w = a9q F T x a b β w := by
  unfold a9q
  congr 1 <;> apply intervalIntegral.integral_congr <;> intro s hs <;>
    dsimp only <;>
    rw [h ((uIcc_of_le hab ▸ hs) : s ∈ Icc a b)]
theorem yWe {J : Set ℝ} {F : bY n X J}
    {T a b : ℝ} (hab : a ≤ b) (x : X) {α β : ℝ → X}
    (h : EqOn α β (Icc a b)) (w : axc (EuclideanSpace ℝ (Fin n)) a b)
    (hmin : deB F T x a b α w) :
    deB F T x a b β w := by
  intro ξ hξ hξa hξb bQm v hv
  rw [← yWd hab x h w]
  exact hmin ξ hξ (hξa.trans (h ⟨le_rfl, hab⟩).symm)
    (hξb.trans (h ⟨hab, le_rfl⟩).symm) bQm v hv
end Metric
variable [ed8 : ConnectedSpace M] [mT3 : T3Space M]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 800000 in
theorem yV7 {J : Set ℝ} {F : bY n M J}
    {T iE τ₁ τ₂ s : ℝ} (jo : kD.{u})
    (ko : Icc (T - iE) T ⊆ J)
    (acn : azg F (Icc (T - iE) T))
    (hτ₂ : τ₂ ≤ iE) (p : adA F T τ₁ τ₂)
    (hp : aEx F T τ₁ τ₂ p)
    (hs : s ∈ Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)) :
    letI : MetricSpace M := byY (F.metric T)
    ∃ (a b : ℝ) (x : M) (w : axc (EuclideanSpace ℝ (Fin n)) a b),
      Real.sqrt τ₁ < a ∧ a < s ∧ s < b ∧ b < Real.sqrt τ₂ ∧
      MapsTo (aB2 p.curve) (Icc a b)
        (chartAt (EuclideanSpace ℝ (Fin n)) x).source ∧
      (∀ r ∈ Icc a b, extChartAt (𝓡 n) x (aB2 p.curve r) =
        extChartAt (𝓡 n) x (aB2 p.curve a) + ∫ q in a..r, w q) ∧
      deB F T x a b (aB2 p.curve) w := by
  letI : MetricSpace M := byY (F.metric T)
  letI : LocallyCompactSpace M :=
    Manifold.locallyCompact_of_finiteDimensional (M := M) (𝓡 n)
  obtain ⟨γ, hγ, drz⟩ := qbr p
  have hγa : γ (Real.sqrt τ₁) = p.curve τ₁ := by
    rw [drz ⟨le_rfl, Real.sqrt_le_sqrt p.ordered.le⟩]
    simp only [aB2, Real.sq_sqrt p.nonnegative]
  have hγb : γ (Real.sqrt τ₂) = p.curve τ₂ := by
    rw [drz ⟨Real.sqrt_le_sqrt p.ordered.le, le_rfl⟩]
    simp only [aB2, Real.sq_sqrt (p.nonnegative.trans p.ordered.le)]
  have hanti : Antitone (fun _ : ℕ ↦ ag4 F T τ₁ τ₂ p.curve) :=
    fun _ _ _ ↦ le_rfl
  have hmin : Tendsto (fun _ : ℕ ↦ ag4 F T τ₁ τ₂ p.curve)
      atTop (𝓝 (sInf (cvE F T τ₁ τ₂ (p.curve τ₁) (p.curve τ₂)))) := by
    rw [(yWc hp).csInf_eq]
    exact tendsto_const_nhds
  have hlim : TendstoUniformlyOn (fun _ : ℕ ↦ aB2 p.curve) γ atTop
      (Icc (Real.sqrt τ₁) (Real.sqrt τ₂)) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    exact Eventually.of_forall (fun _ r hr ↦ by simpa only [drz hr, dist_self] using hε)
  obtain ⟨m, t, x, K, j, ht, hta, htb, hK, haj, hjs, hsj, hjb⟩ :=
    f0h
      (fun x : M ↦ (chartAt (EuclideanSpace ℝ (Fin n)) x).source)
      (fun x ↦ (chartAt (EuclideanSpace ℝ (Fin n)) x).open_source)
      (fun y ↦ ⟨y, mem_chart_source _ y⟩) hs γ hγ
  obtain ⟨w, hw, hsum⟩ := @mhP n M ed5 ed6 ed7
    ed8 mT3 J F T iE τ₁ τ₂ jo ko acn p.nonnegative p.ordered hτ₂
    (p.curve τ₁) (p.curve τ₂) (fun _ ↦ p) hanti hmin γ hγ hlim m t ht hta htb x K hK
  have hsrc (i : Fin m) : MapsTo γ (Icc (t i.castSucc) (t i.succ))
      (chartAt (EuclideanSpace ℝ (Fin n)) (x i)).source :=
    fun r hr ↦ (hK i).2.2 (interior_subset ((hK i).2.1 (mem_image_of_mem γ hr)))
  have hsum' : (∑ i, a9q F T (x i) (t i.castSucc) (t i.succ) γ (w i)) ≤
      sInf (cvE F T τ₁ τ₂ (γ (t 0)) (γ (t (Fin.last m)))) := by
    simpa only [a9q, hta, htb, hγa, hγb] using hsum
  have hlocal : deB F T (x j) (t j.castSucc) (t j.succ) γ (w j) := by
    intro ξ hξ hξa hξb bQm v hv
    exact gMb jo p.bhj ko acn p.nonnegative p.ordered hτ₂
      t ht hta htb γ hγ.continuousOn x hsrc w hw hsum' j ξ hξ hξa hξb bQm v hv
  have heq : EqOn γ (aB2 p.curve) (Icc (t j.castSucc) (t j.succ)) :=
    drz.mono (Icc_subset_Icc haj.le hjb.le)
  have hab : t j.castSucc ≤ t j.succ := (hjs.trans hsj).le
  refine ⟨t j.castSucc, t j.succ, x j, w j, haj, hjs, hsj, hjb, ?_, ?_, ?_⟩
  · intro r hr
    rw [← heq hr]
    exact hsrc j hr
  · intro r hr
    rw [← heq hr, ← heq ⟨le_rfl, hab⟩]
    exact hw j r hr
  · exact yWe hab (x j) heq (w j) hlocal
end PoincareMT.acL
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.acL
section yXn
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
def auF (C : Set ℝ) (U : Set E) (f : ℝ × E → H)
    (z : ℝ × E) : E →L[ℝ] H :=
  (fderivWithin ℝ f (C ×ˢ U) z).comp (ContinuousLinearMap.inr ℝ ℝ E)
theorem btF {C : Set ℝ} {U : Set E}
    (hC : UniqueDiffOn ℝ C) (hU : IsOpen U) (f : ℝ × E → H)
    (hf : ContDiffOn ℝ ∞ f (C ×ˢ U)) :
    ContDiffOn ℝ ∞ (auF C U f) (C ×ˢ U) :=
  (hf.fderivWithin (hC.prod hU.uniqueDiffOn) (by simp)).clm_comp contDiffOn_const
theorem bdT {C : Set ℝ} {U : Set E}
    (hU : IsOpen U) (f : ℝ × E → H) (hf : ContDiffOn ℝ ∞ f (C ×ˢ U))
    {s : ℝ} {x : E} (hs : s ∈ C) (hx : x ∈ U) :
    HasFDerivAt (fun y : E ↦ f (s, y)) (auF C U f (s, x)) x := by
  have hi : HasFDerivAt (fun y : E ↦ (s, y)) (ContinuousLinearMap.inr ℝ ℝ E) x := by
    convert (hasFDerivAt_const s x).prodMk (hasFDerivAt_id x) using 1 <;> ext v <;> simp
  have hd := ((hf (s, x) ⟨hs, hx⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt
  exact (hd.comp x hi.hasFDerivWithinAt (fun y hy ↦ ⟨hs, hy⟩)).hasFDerivAt
    (hU.mem_nhds hx)
theorem c1s {C : Set ℝ} {U : Set E}
    (hU : IsOpen U) (f : ℝ × E → H) {s : ℝ} {x : E}
    (hs : C ∈ 𝓝 s) (hx : x ∈ U) :
    auF C U f (s, x) = aAB f (s, x) := by
  unfold auF aAB
  rw [fderivWithin_of_mem_nhds (prod_mem_nhds hs (hU.mem_nhds hx))]
end yXn
universe u
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
noncomputable local instance afp7 :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afp8 :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
noncomputable local instance afp9 :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afqa :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
theorem btE {J : Set ℝ} (F : bY n M J)
    (T : ℝ) (x : M) {C : Set ℝ} (htime : ∀ s ∈ C, T - s ^ 2 ∈ J) :
    ContDiffOn ℝ ∞ (ac9 F T x)
      (C ×ˢ (extChartAt (𝓡 n) x).target) := by
  have miF : ContMDiffOn (𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n))) (𝓘(ℝ, ℝ)) ∞
      (fun z : ℝ × EuclideanSpace ℝ (Fin n) ↦ T - z.1 ^ 2)
      (C ×ˢ (extChartAt (𝓡 n) x).target) :=
    (contDiff_const.sub (contDiff_fst.pow 2)).contMDiff.contMDiffOn
  have hpoint : ContMDiffOn (𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n))) (𝓡 n) ∞
      (fun z : ℝ × EuclideanSpace ℝ (Fin n) ↦ (extChartAt (𝓡 n) x).symm z.2)
      (C ×ˢ (extChartAt (𝓡 n) x).target) :=
    (contMDiffOn_extChartAt_symm (I := 𝓡 n) x).comp
      contDiff_snd.contMDiff.contMDiffOn (fun _ hz ↦ hz.2)
  apply ContMDiffOn.contDiffOn
  apply (j13 F x).comp (miF.prodMk hpoint)
  intro z hz
  refine ⟨htime z.1 hz.1, ?_⟩
  simpa only [extChartAt_source] using (extChartAt (𝓡 n) x).map_target hz.2
theorem cRW {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T : ℝ) (x : M) {C : Set ℝ}
    (htime : ∀ s ∈ C, T - s ^ 2 ∈ J) :
    ContDiffOn ℝ ∞ (ay9 F T x)
      (C ×ˢ (extChartAt (𝓡 n) x).target) := by
  have miF : ContMDiffOn (𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n))) (𝓘(ℝ, ℝ)) ∞
      (fun z : ℝ × EuclideanSpace ℝ (Fin n) ↦ T - z.1 ^ 2)
      (C ×ˢ (extChartAt (𝓡 n) x).target) :=
    (contDiff_const.sub (contDiff_fst.pow 2)).contMDiff.contMDiffOn
  have hpoint : ContMDiffOn (𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n))) (𝓡 n) ∞
      (fun z : ℝ × EuclideanSpace ℝ (Fin n) ↦ (extChartAt (𝓡 n) x).symm z.2)
      (C ×ˢ (extChartAt (𝓡 n) x).target) :=
    (contMDiffOn_extChartAt_symm (I := 𝓡 n) x).comp
      contDiff_snd.contMDiff.contMDiffOn (fun _ hz ↦ hz.2)
  have hsc := (jo.azp n M J F).comp (miF.prodMk hpoint)
    (fun z hz ↦ ⟨htime z.1 hz.1, mem_univ _⟩)
  exact (contDiff_const.mul (contDiff_fst.pow 2)).contDiffOn.mul hsc.contDiffOn
theorem dbL {J : Set ℝ} (F : bY n M J)
    (T : ℝ) (x : M) {s : ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ (extChartAt (𝓡 n) x).target) :
    IsUnit (aGl F T x (s, y)) := by
  apply dkt
  intro v hv
  apply eug _ _ v hv
  simpa only [extChartAt_source] using (extChartAt (𝓡 n) x).map_target hy
theorem j1K {J : Set ℝ} (F : bY n M J)
    (T : ℝ) (x : M) {C : Set ℝ} (htime : ∀ s ∈ C, T - s ^ 2 ∈ J) :
    ContDiffOn ℝ ∞ (fun z ↦ Ring.inverse (aGl F T x z))
      (C ×ˢ (extChartAt (𝓡 n) x).target) := by
  apply d3Z
  · unfold aGl InnerProductSpace.continuousLinearMapOfBilin
    exact contDiffOn_const.clm_comp (btE F T x htime)
  · intro z hz
    exact dbL F T x hz.2
def aSd {J : Set ℝ} (F : bY n M J)
    (T : ℝ) (x : M) (C : Set ℝ)
    (s : ℝ) (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  let v := Ring.inverse (aGl F T x (s, z.1)) z.2
  (v, aQC
    (auF C (extChartAt (𝓡 n) x).target (ac9 F T x) (s, z.1))
    (auF C (extChartAt (𝓡 n) x).target (ay9 F T x) (s, z.1)) v)
set_option maxHeartbeats 800000 in
theorem eQW {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T : ℝ) (x : M) {C : Set ℝ}
    (hC : UniqueDiffOn ℝ C) (htime : ∀ s ∈ C, T - s ^ 2 ∈ J) :
    ContDiffOn ℝ ∞ (Function.uncurry (aSd F T x C))
      (C ×ˢ ((extChartAt (𝓡 n) x).target ×ˢ univ)) := by
  let Ω := C ×ˢ ((extChartAt (𝓡 n) x).target ×ˢ
    (univ : Set (EuclideanSpace ℝ (Fin n))))
  let k := fun z : ℝ × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦ (z.1, z.2.1)
  have hk : ContDiffOn ℝ ∞ k Ω := contDiffOn_fst.prodMk contDiffOn_snd.fst
  have hmap : MapsTo k Ω (C ×ˢ (extChartAt (𝓡 n) x).target) :=
    fun z hz ↦ ⟨hz.1, hz.2.1⟩
  have hB := (j1K F T x htime).comp hk hmap
  have hv := hB.clm_apply contDiffOn_snd.snd
  have hU := isOpen_extChartAt_target (I := 𝓡 n) x
  have hDG := (btF hC hU _
    (btE F T x htime)).comp hk hmap
  have hDV := (btF hC hU _
    (cRW F jo T x htime)).comp hk hmap
  have hQ := (fQu (E := EuclideanSpace ℝ (Fin n))).comp_contDiffOn
    ((hDG.prodMk hDV).prodMk hv)
  exact hv.prodMk hQ
end PoincareMT.acL
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [T3Space M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
theorem y3Y
    (G : alj F T iE p) (hmax : 0 < iE)
    (hT : T ∈ J) (ko : Icc (T - iE) T ⊆ J)
    (acn : azg F (Icc (T - iE) T))
    (x : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun τ : ℝ ↦ bUr G τ x) (𝓝[>] (0 : ℝ))
      (𝓝 ((2 : ℝ) ^ n * Real.exp (-‖x‖ ^ 2))) :=
  (qdW G hmax hT ko acn x).congr'
    (y3W G x).symm
variable [ConnectedSpace M]
theorem y3Z
    (hL : an6 F T iE) (akk : aKl F T iE)
    (G : alj F T iE p) (hmax : 0 < iE)
    (hT : T ∈ J) (ko : Icc (T - iE) T ⊆ J)
    (acn : azg F (Icc (T - iE) T))
    (x : EuclideanSpace ℝ (Fin n)) {τ : ℝ}
    (hreg : (apY (F.metric T) p x, τ) ∈ G.toapa.ahS) :
    bQo G τ x ≤ (2 : ℝ) ^ n * Real.exp (-‖x‖ ^ 2) := by
  obtain ⟨hτ, _, _, _⟩ := hreg.1
  apply ge_of_tendsto (qdW G hmax hT ko acn x)
  filter_upwards [Ioo_mem_nhdsGT hτ] with s hs
  exact mj0 ko hL akk G x
    (G.fpq _ τ hreg s hs.1 hs.2.le) hreg hs.2.le
theorem j2I
    (hL : an6 F T iE) (akk : aKl F T iE)
    (G : alj F T iE p) (hmax : 0 < iE)
    (hT : T ∈ J) (ko : Icc (T - iE) T ⊆ J)
    (acn : azg F (Icc (T - iE) T))
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    bUr G τ x ≤ (2 : ℝ) ^ n * Real.exp (-‖x‖ ^ 2) := by
  classical
  by_cases hx : x ∈ (aym G τ).source
  · rw [bUr, indicator_of_mem hx]
    exact y3Z hL akk G hmax hT ko
      acn x (by rwa [dGi] at hx)
  · simpa only [bUr, indicator_of_notMem hx] using
      (j2H n x).le
theorem f1T
    (hL : an6 F T iE) (akk : aKl F T iE)
    (G : alj F T iE p) (hmax : 0 < iE)
    (hT : T ∈ J) (ko : Icc (T - iE) T ⊆ J)
    (acn : azg F (Icc (T - iE) T))
    {τ : ℝ} (hτ : 0 < τ) (aaJ : τ < iE) :
    Integrable (bUr G τ) := by
  apply (gAu n).mono'
    (qeh G hτ aaJ).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs, abs_of_nonneg (gMz G hτ x)]
  exact j2I hL akk G hmax hT ko acn τ x
end PoincareMT.abG
end
section
set_option backward.isDefEq.respectTransparency true
open Set MeasureTheory
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
def eel (G : alj F T iE p)
    (A : Set (M × ℝ)) (τ : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  (aym G τ).source ∩
    (fun x ↦ (aym G τ x, τ)) ⁻¹' A
theorem y31 (G : alj F T iE p)
    {A : Set (M × ℝ)} (hA : IsOpen A) (τ : ℝ) :
    IsOpen (eel G A τ) :=
  ((aym G τ).continuousOn.prodMk continuousOn_const).isOpen_inter_preimage
    (aym G τ).open_source hA
noncomputable def cT8 (G : alj F T iE p)
    (A : Set (M × ℝ)) (τ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (eel G A τ).indicator (bQo G τ) x
theorem mj1 (G : alj F T iE p)
    (A : Set (M × ℝ)) {τ : ℝ} (hτ : 0 < τ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ cT8 G A τ x := by
  classical
  by_cases hx : x ∈ eel G A τ
  · simpa only [cT8, indicator_of_mem hx] using
      mjZ G hτ x
  · simp only [cT8, indicator_of_notMem hx, le_refl]
theorem y32 (G : alj F T iE p)
    {A : Set (M × ℝ)} (hA : IsOpen A) {τ : ℝ} (hτ : 0 < τ) (hmax : τ < iE) :
    Measurable (cT8 G A τ) := by
  classical
  have hc : ContinuousOn (bQo G τ)
      (eel G A τ) :=
    (mjF G hτ hmax).continuousOn
  exact hc.measurable_piecewise continuousOn_const
      (y31 G hA τ).measurableSet
theorem y33 (G : alj F T iE p)
    (A : Set (M × ℝ)) {τ : ℝ} (hτ : 0 < τ) (x : EuclideanSpace ℝ (Fin n)) :
    cT8 G A τ x ≤ bUr G τ x := by
  classical
  by_cases hx : x ∈ eel G A τ
  · simp only [cT8, bUr,
      indicator_of_mem hx, indicator_of_mem hx.1, le_refl]
  · simpa only [cT8, indicator_of_notMem hx] using
      gMz G hτ x
theorem y34 (G : alj F T iE p)
    {A : Set (M × ℝ)} (hA : j2s F T iE p A)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    eel G A b ⊆ eel G A a := by
  intro x hx
  have hreg : (apY (F.metric T) p x, b) ∈
      G.toapa.ahS := by
    simpa only [dGi, mem_ofPred_eq] using hx.1
  have iFb := G.fpq _ b hreg a ha hab
  refine ⟨?_, ?_⟩
  · simpa only [dGi, mem_ofPred_eq] using iFb
  · obtain ⟨r, hr⟩ := hA.2.2 (aym G b x, b) hx.2
    obtain ⟨_, _, _, huniq⟩ := hreg.1
    have heq := huniq r.path r.fiH
      (by simpa only [drE] using r.fiI) r.minimizing
    have abf := hr a ⟨ha, hab⟩
    rw [heq ⟨ha.le, hab⟩] at abf
    simpa only [mem_preimage, drE] using abf
variable [ConnectedSpace M]
theorem y35
    (ko : Icc (T - iE) T ⊆ J) (hL : an6 F T iE)
    (akk : aKl F T iE)
    (G : alj F T iE p) {A : Set (M × ℝ)}
    (hA : j2s F T iE p A) (x : EuclideanSpace ℝ (Fin n)) :
    AntitoneOn (fun τ ↦ cT8 G A τ x) (Ioo 0 iE) := by
  classical
  intro a ha b hb hab
  by_cases hx : x ∈ eel G A b
  · have hxa := y34 G hA ha.1 hab hx
    have hreg : (apY (F.metric T) p x, b) ∈
        G.toapa.ahS := by
      simpa only [dGi, mem_ofPred_eq] using hx.1
    have iFb := G.fpq _ b hreg a ha.1 hab
    simp only [cT8, indicator_of_mem hx, indicator_of_mem hxa]
    exact mj0 ko hL akk G x iFb hreg hab
  · simpa only [cT8, indicator_of_notMem hx] using
      mj1 G A ha.1 x
end PoincareMT.abG
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter Metric MeasureTheory
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [ConnectedSpace M] [T3Space M] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ}
set_option backward.isDefEq.respectTransparency false in
theorem yZX
    (hL : an6 F T iE) (akk : aKl F T iE)
    (ko : Icc (T - iE) T ⊆ J) (p : M) (τ : ℝ)
    (hτ : 0 < τ) (hmax : τ < iE) (φ : M → ℝ)
    (hφ : ContMDiff (𝓡 n) (𝓘(ℝ, ℝ)) ∞ φ) (hc : HasCompactSupport φ)
    (hpos : ∀ q, 0 ≤ φ q) :
    Integrable (f1J F T p τ φ)
      (m7 (F.metric (T - τ))) ∧
    Integrable (dVD F T p τ φ)
      (m7 (F.metric (T - τ))) ∧
    0 ≤ ∫ q, f1J F T p τ φ q
      ∂m7 (F.metric (T - τ)) ∧
    (∫ q, dVD F T p τ φ q
      ∂m7 (F.metric (T - τ))) ≤ 0 := by
  obtain ⟨R⟩ := qcY hL akk ko p
  let g := F.metric (T - τ)
  let D := F.connection (T - τ)
  let μ := m7 g
  let u := fun q ↦ aat F T p q τ
  let H := fun q ↦ -deriv (fun s ↦ aat F T p q s) τ +
    ((n : ℝ) / 2 - u q) / τ
  have hreg : ∀ᵐ q ∂μ, (q, τ) ∈ R.ahS :=
    ae_iff.mpr (R.iCj τ hτ hmax)
  have hu : Continuous u := R.continuous.comp_continuous
    (continuous_id.prodMk continuous_const) (fun _ ↦ ⟨mem_univ _, hτ, hmax⟩)
  have hH : Measurable H := y0q hL akk hτ hmax
  have hlocal : ∀ q₀ : M, ∃ U : Set M, IsOpen U ∧ q₀ ∈ U ∧
      ∀ ψ : M → ℝ, ContMDiff (𝓡 n) (𝓘(ℝ, ℝ)) ∞ ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ U → (∀ q, 0 ≤ ψ q) →
        Integrable (fun q ↦ ψ q * H q - u q * D.laplacian ψ q) μ ∧
        0 ≤ ∫ q, ψ q * H q - u q * D.laplacian ψ q ∂μ := by
    intro q₀
    obtain ⟨r, K, S, A, hr, hK, hS, hA, htarget, aUd, hcoeff, hbound⟩ :=
      y3h hL akk p q₀ R hτ hmax
    let e := extChartAt (𝓡 n) q₀
    let U := e.source ∩ e ⁻¹' ball (e q₀) r
    refine ⟨U, (continuousOn_extChartAt (I := 𝓡 n) q₀).isOpen_inter_preimage
      (isOpen_extChartAt_source q₀) isOpen_ball,
      ⟨mem_extChartAt_source q₀, mem_ball_self hr⟩, ?_⟩
    intro ψ hψ hψc hψs dOz
    apply y3i g D q₀ hu hH hr hK hS hA
      htarget aUd hcoeff ?_ ?_ hψ hψc hψs dOz
    · filter_upwards [hreg] with q hq
      obtain ⟨w⟩ := R.dFY (q, τ) hq
      exact ⟨(iE1 w).of_le (by decide : (2 : ℕ∞ω) ≤ ∞),
        y3j akk w⟩
    · filter_upwards [hreg] with q hq hqs hqb
      have h := hbound (extChartAt (𝓡 n) q₀ q) hqb
      simpa only [(extChartAt (𝓡 n) q₀).left_inv hqs] using h
        (by simpa only [(extChartAt (𝓡 n) q₀).left_inv hqs] using hq)
  have aaj := y3k D μ u H hlocal φ hφ hc hpos
  have heq : f1J F T p τ φ =ᵐ[μ]
      (fun q ↦ φ q * H q - u q * D.laplacian φ q) ∧
      dVD F T p τ φ =ᵐ[μ]
      (fun q ↦ -2 * (φ q * H q - u q * D.laplacian φ q)) := by
    constructor
    · filter_upwards [hreg] with q hq
      obtain ⟨w⟩ := R.dFY (q, τ) hq
      exact (qd3 akk w φ).1
    · filter_upwards [hreg] with q hq
      obtain ⟨w⟩ := R.dFY (q, τ) hq
      exact (qd3 akk w φ).2
  refine ⟨aaj.1.congr heq.1.symm, (aaj.1.const_mul (-2)).congr heq.2.symm, ?_, ?_⟩
  · rw [integral_congr_ae heq.1]
    exact aaj.2
  · rw [integral_congr_ae heq.2, integral_const_mul]
    nlinarith [aaj.2]
end PoincareMT.abG
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open scoped Manifold ContDiff Bundle
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T3Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem mmi
    (D : aO g) (hc : mC g) {f : M → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) {C : ℝ} (hC : 0 ≤ C)
    (aze : ∀ x : M, ∀ v : TangentSpace (𝓡 n) x,
      |D.k8 f x v v| ≤ C * g.inner x v v) :
    ∃ Φ : ℝ → M → M,
      (∀ x, Φ 0 x = x) ∧
      (∀ x, IsMIntegralCurve (I := 𝓡 n) (fun t => Φ t x) (D.gradient f)) ∧
      (∀ s t x, Φ (s + t) x = Φ s (Φ t x)) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ (Function.uncurry Φ) := by
  exact Poincare.Manifold.qhA
    (D.bp1 hf)
    (fun x A _ => D.zcU hc hf hC aze x A)
end PoincareMT.aO
end
end
section
noncomputable section
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.cig
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [ConnectedSpace M]
  {S : akq 3 M} {G : apL S}
omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [ConnectedSpace M] in
private theorem zdv {g h : RiemannianMetric 3 M}
    (D : aO g) (D' : aO h) (heq : g = h)
    (hc : aC7 g D) :
    aC7 h D' := by
  subst h
  obtain ⟨c, hc, hsec⟩ := hc
  refine ⟨c, hc, fun x u v hu hv huv => ?_⟩
  have heq : D'.oH x u v = D.oH x u v := by
    simp only [aO.oH, D'.bHY D]
  rw [heq]
  exact hsec x u v hu hv huv
theorem zdw (C : cig G) :
    aC7 S.metric S.connection :=
  zdv (G.flow.connection (-1)) S.connection G.drH
    (C.gKY (-1) (by norm_num))
theorem qhG (C : cig G)
    (x : M) (u v : TangentSpace (𝓡 3) x)
    (acN : S.metric.inner x u u * S.metric.inner x v v -
      (S.metric.inner x u v) ^ 2 ≠ 0) :
    S.connection.oH x u v = (1 / 4 : ℝ) := by
  let : CompactSpace M := C.compact
  obtain ⟨c, _, hsec⟩ := C.zdw
  have hall (y : M) (a b : TangentSpace (𝓡 3) y)
      (hab : S.metric.inner y a a * S.metric.inner y b b -
        (S.metric.inner y a b) ^ 2 ≠ 0) :
      S.connection.oH y a b = c :=
    S.connection.cOk y c (hsec y) a b hab
  have m5 (y : M) (a b : TangentSpace (𝓡 3) y) :
      S.connection.e4 y a b = 2 * c * S.metric.inner y a b := by
    have h := S.connection.eHF y c (hall y) a b
    norm_num at h
    exact h
  have hunit (y : M) : ∃ a : TangentSpace (𝓡 3) y, S.metric.inner y a a = 1 := by
    let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
      ⟨S.metric.toRiemannianMetric⟩
    let i : Fin (Module.finrank ℝ (TangentSpace (𝓡 3) y)) := ⟨0, by simp [TangentSpace]⟩
    refine ⟨S.metric.orthonormalBasis y i, ?_⟩
    change inner ℝ (S.metric.orthonormalBasis y i) (S.metric.orthonormalBasis y i) = 1
    simp
  obtain ⟨p, _, hp⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    S.b2G.continuous.continuousOn
  obtain ⟨q, _, hq⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    S.b2G.continuous.continuousOn
  obtain ⟨a, ha⟩ := hunit p
  obtain ⟨b, hb⟩ := hunit q
  have hmax := S.connection.kKI S.b2G
    (hp.isLocalMax (by simp)) a
  have hmin := S.connection.nSF S.b2G
    (hq.isLocalMin (by simp)) b
  have zdx := S.bMT p a a
  have zdy := S.bMT q b b
  rw [m5, ha] at zdx
  rw [m5, hb] at zdy
  have hc : c = (1 / 4 : ℝ) := by linarith
  rw [hall x u v acN, hc]
theorem zdz (C : cig G)
    (x : M) (u v : TangentSpace (𝓡 3) x) :
    S.connection.e4 x u v = (1 / 2 : ℝ) * S.metric.inner x u v := by
  have h := S.connection.eHF x (1 / 4)
    (C.qhG x) u v
  norm_num at h
  exact h
theorem j3D (C : cig G)
    (t : ℝ) (ht : t < 0) (x : M) (u v : TangentSpace (𝓡 3) x) :
    (G.flow.metric t).inner x u v = (-t) * S.metric.inner x u v :=
  G.zdA C.zdz t ht x u v
end PoincareMT.cig
end
end
section
noncomputable section
open Set Filter Bundle
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T3Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
theorem zgt (g : RiemannianMetric n M)
    (hc : mC g) (X : (x : M) → TangentSpace (𝓡 n) x)
    (hX : ContMDiff (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% X))
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ x, g.cV x (X x) ≤ B) :
    ∃ Φ : ℝ → M → M,
      (∀ x, Φ 0 x = x) ∧
      (∀ x, IsMIntegralCurve (I := 𝓡 n) (fun t => Φ t x) X) ∧
      (∀ s t x, Φ (s + t) x = Φ s (Φ t x)) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ (Function.uncurry Φ) := by
  apply Poincare.Manifold.qhA hX
  intro x A hA
  refine ⟨{y | g.edist x y ≤ ENNReal.ofReal (A * B)},
    g.aEl hc x (A * B), ?_⟩
  intro a ha haA γ h0 hγ amZ t ht
  have hz : (0 : ℝ) ∈ Ioo (-a) a := ⟨by linarith, ha⟩
  have oM (s : ℝ) (hs : s ∈ Ioo (-a) a) :
      g.cV (γ s) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1) ≤ B := by
    rw [(amZ.isMIntegralCurveAt (isOpen_Ioo.mem_nhds hs)).hasMFDerivAt.mfderiv]
    change g.cV (γ s) ((1 : ℝ) • X (γ s)) ≤ B
    simpa only [one_smul] using hbound (γ s)
  change g.edist x (γ t) ≤ ENNReal.ofReal (A * B)
  rw [← h0]
  rcases le_total 0 t with ht0 | ht0
  · have hsub : Icc 0 t ⊆ Ioo (-a) a := fun s hs =>
      ⟨hz.1.trans_le hs.1, hs.2.trans_lt ht.2⟩
    apply (g.em5 isOpen_Ioo hγ ht0 hsub
      (fun s hs => oM s (hsub hs))).trans
    apply ENNReal.ofReal_le_ofReal
    nlinarith [ht.2.trans_le haA]
  · have hsub : Icc t 0 ⊆ Ioo (-a) a := fun s hs =>
      ⟨ht.1.trans_le hs.1, hs.2.trans_lt hz.2⟩
    have hsym : g.edist (γ 0) (γ t) = g.edist (γ t) (γ 0) := by
      let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
        ⟨g.toRiemannianMetric⟩
      exact Manifold.riemannianEDist_comm
    rw [hsym]
    apply (g.em5 isOpen_Ioo hγ ht0 hsub
      (fun s hs => oM s (hsub hs))).trans
    apply ENNReal.ofReal_le_ofReal
    nlinarith [ht.1]
end PoincareMT.RiemannianMetric
end
end
section
open Set MeasureTheory Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.oz
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [ConnectedSpace M]
theorem qjQ (K : oz 2 M) (p : M) (s : ℝ) :
    aBX K.flow 0 (fun _ => p) s =
      Real.sqrt s * (K.flow.connection (-s)).aF p := by
  simp [aBX, jV, mfderiv_const, zero_sub]
  left
  exact congrArg (fun t => (K.flow.connection t).aF p) (zero_sub s)
theorem zj7 (K : oz 2 M)
    (p : M) {τ : ℝ} :
    ContinuousOn (aBX K.flow 0 (fun _ => p)) (Icc 0 τ) := by
  have hmap : MapsTo (fun s : ℝ => -s) (Icc 0 τ) (Iic 0) := by
    intro s hs
    change -s ≤ 0
    linarith [hs.1]
  have hR := (K.flow.evc p).comp
    continuous_neg.continuousOn hmap
  have heq := funext (K.qjQ p)
  rw [heq]
  exact Real.continuous_sqrt.continuousOn.mul hR
noncomputable def mne (K : oz 2 M)
    (p : M) {τ : ℝ} (hτ : 0 < τ) : adA K.flow 0 0 τ where
  curve := fun _ => p
  nonnegative := le_rfl
  ordered := hτ
  bhj := by simp
  agF s hs := by simpa using hs.1
  continuous := continuousOn_const
  regular := contMDiffOn_const
  a1G := (K.zj7 p).intervalIntegrable_of_Icc hτ.le
theorem qgE (K : oz 2 M)
    (p : M) {τ C : ℝ} (hτ : 0 < τ) (hC : 0 ≤ C)
    (hR : ∀ s ∈ Icc 0 τ, (K.flow.connection (-s)).aF p ≤ C) :
    aat K.flow 0 p p τ ≤ C * τ / 2 := by
  have abf := K.cve (K.mne p hτ) rfl rfl
  have hbound : ag4 K.flow 0 0 τ (fun _ => p) ≤
      τ * (Real.sqrt τ * C) := by
    have h := intervalIntegral.integral_mono_on hτ.le
      (K.mne p hτ).a1G (intervalIntegrable_const)
      (fun s hs => show aBX K.flow 0 (fun _ => p) s ≤ Real.sqrt τ * C from by
        rw [K.qjQ]
        exact (mul_le_mul_of_nonneg_left (hR s hs) (Real.sqrt_nonneg s)).trans
          (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hs.2) hC))
    simpa only [ag4, mne,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul] using h
  have hsq : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  calc
    aat K.flow 0 p p τ ≤
        ag4 K.flow 0 0 τ (fun _ => p) / (2 * Real.sqrt τ) := abf
    _ ≤ (τ * (Real.sqrt τ * C)) / (2 * Real.sqrt τ) :=
      div_le_div_of_nonneg_right hbound (mul_nonneg (by norm_num) hsq.le)
    _ = C * τ / 2 := by field_simp
theorem zj8 (K : oz 2 M) (p : M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ ∈ Ioc (0 : ℝ) 1,
      aat K.flow 0 p p τ ≤ C * τ / 2 := by
  have hmap : MapsTo (fun s : ℝ => -s) (Icc (0 : ℝ) 1) (Iic 0) := by
    intro s hs
    change -s ≤ 0
    linarith [hs.1]
  have hR := (K.flow.evc p).comp
    continuous_neg.continuousOn hmap
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hR
  have hbound (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      (K.flow.connection (-s)).aF p ≤ C := hC ⟨s, hs, rfl⟩
  have hC0 : 0 ≤ C := by
    have hR0 := (K.flow.connection (-0)).ezb p
      (K.au2 (-0) (by norm_num) p)
    have h := hbound 0 (by simp)
    exact hR0.trans h
  refine ⟨C, hC0, fun τ hτ => K.qgE p hτ.1 hC0 ?_⟩
  intro s hs
  exact hbound s ⟨hs.1, hs.2.trans hτ.2⟩
theorem zj2 (K : oz 2 M) (p : M) :
    Tendsto (fun τ => aat K.flow 0 p p τ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := K.zj8 p
  have ht : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have j4 : Tendsto (fun τ : ℝ => C * τ / 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (ht.const_mul C).div_const 2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds j4
  · exact Eventually.of_forall (fun τ => K.mnd p p τ)
  · filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with τ hτ
    exact hC τ hτ
end PoincareMT.oz
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [ConnectedSpace M]
structure fl3 : Prop where
  compactness :
    ∀ {T' T : ℝ}, T' < 0 → 0 < T →
      ∀ H : axa 2 T' T,
        Nonempty (b17 H)
  m18 :
    ∀ (K : oz 2 M) (S : afq K),
      mcx S
structure qjM
    (K : oz 2 M) : Prop where
  classify :
    ∀ S : afq K,
      ∃ L : awI S,
        mna S L
structure lPr : Prop where
  zcL : ∀ K : oz 2 M,
    Nonempty (qjM K)
  zcN : ∀ S : akq 2 M,
    Nonempty (mml S)
  eT6 : ∀ K : oz 2 M,
    Nonempty (bC7 K)
end PoincareMT
end
section
noncomputable section
set_option maxHeartbeats 800000
open Set Filter Bundle
open scoped Manifold ContDiff Topology BigOperators
namespace Poincare.bY.Splitting
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
theorem vM4 (k : ℕ) (A : E →L[ℝ] E) (B : H →L[ℝ] H)
    (P : E ≃ₗᵢ[ℝ] H)
    (h : ∀ v, inner ℝ (A v) v = inner ℝ (B (P v)) (P v)) :
    doI k A = doI k B := by
  unfold doI
  congr 1
  ext r
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨P ∘ v, P.toLinearIsometry.orthonormal_comp_iff.mpr hv, ?_⟩
    simp only [dSl, Function.comp_apply, h]
  · rintro ⟨v, hv, rfl⟩
    refine ⟨P.symm ∘ v, P.symm.toLinearIsometry.orthonormal_comp_iff.mpr hv, ?_⟩
    simp only [dSl, Function.comp_apply, h, P.apply_symm_apply]
private def fiM {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ E) (c : ι → ι → ℝ) : E →L[ℝ] E :=
  ∑ i, ∑ j, c i j • (innerSL ℝ (e i)).smulRight (e j)
private theorem vM5 {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ E) (c : ι → ι → ℝ) (i : ι) :
    fiM e c (e i) = ∑ j, c i j • e j := by
  classical
  simp [fiM, OrthonormalBasis.inner_eq_ite]
private theorem vM6 {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ E) (c : ι → ι → ℝ) (i j : ι) :
    inner ℝ (fiM e c (e i)) (e j) = c i j := by
  classical
  rw [vM5]
  simp [sum_inner, real_inner_smul_left, e.inner_eq_ite]
private theorem vM7 {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ E) (c : ι → ι → ℝ)
    (B : H →L[ℝ] H) (P : E ≃ₗᵢ[ℝ] H)
    (hc : ∀ i j, c i j = inner ℝ (B (P (e i))) (P (e j))) (v : E) :
    inner ℝ (fiM e c v) v = inner ℝ (B (P v)) (P v) := by
  have lue (i : ι) : fiM e c (e i) = P.symm (B (P (e i))) := by
    apply e.repr.injective
    ext j
    simp only [OrthonormalBasis.repr_apply_apply]
    rw [real_inner_comm, vM6, hc]
    rw [← P.inner_map_map, P.apply_symm_apply]
    exact real_inner_comm _ _
  have heq (x : E) : fiM e c x = P.symm (B (P x)) := by
    rw [← e.sum_repr x]
    simp only [map_sum, map_smul, lue]
  rw [heq]
  rw [← P.inner_map_map, P.apply_symm_apply]
private theorem vM8 {ι X : Type*} [Fintype ι]
    [TopologicalSpace X] (e : OrthonormalBasis ι ℝ E) (c : X → ι → ι → ℝ)
    {S : Set X} (hc : ∀ i j, ContinuousOn (fun q => c q i j) S) :
    ContinuousOn (fun q => fiM e (c q)) S := by
  apply continuousOn_finsetSum
  intro i _
  apply continuousOn_finsetSum
  intro j _
  exact (hc i j).smul continuousOn_const
end Poincare.bY.Splitting
universe u
namespace PoincareMT.bY.Splitting
private theorem kV1
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ H]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (w : ι → H)
    (hw : ∀ i j, inner ℝ (w i) (w j) = inner ℝ (b i) (b j))
    (hdim : Module.finrank ℝ E = Module.finrank ℝ H) :
    ∃ P : E ≃ₗᵢ[ℝ] H, ∀ i, P (b i) = w i := by
  classical
  let L : E →ₗ[ℝ] H := b.toBasis.constr ℝ w
  have hL : Orthonormal ℝ (L ∘ b.toBasis) := by
    rw [orthonormal_iff_ite]
    intro i j
    simp only [Function.comp_apply, L, Module.Basis.constr_basis]
    exact (hw i j).trans ((orthonormal_iff_ite.mp b.orthonormal) i j)
  let f := L.isometryOfOrthonormal b.orthonormal hL
  have hsurj : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp f.injective
  refine ⟨LinearIsometryEquiv.ofSurjective f hsurj, ?_⟩
  intro i
  exact b.toBasis.constr_basis ℝ w i
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {a b : ℝ}
theorem vM9 [T2Space M]
    (hC : ai0.{u}) (hab : a < b)
    (F : bY n M (Icc a b)) (p : M) :
    ∃ (U : Set M) (Y : Fin n → ℝ → (x : M) → TangentSpace (𝓡 n) x),
      IsOpen U ∧ p ∈ U ∧
      (∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 n))
        ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞
        (fun q : ℝ × M => TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) q.2
          (Y i q.1 q.2)) (Icc a b ×ˢ univ)) ∧
      (∀ t ∈ Icc a b, ∀ x ∈ U, ∀ i j,
        (F.metric t).inner x (Y i t x) (Y j t x) = if i = j then 1 else 0) := by
  classical
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨(F.metric b).toRiemannianMetric⟩
  obtain ⟨r, W, hr, _, hW, oC, _, P, hP⟩ :=
    (F.connection b).tAy p
  let V := aO.cZg (n := n) p r
  have hV : IsOpen V := aO.fcm p r
  have hpV : p ∈ V := aO.fco p hr
  obtain ⟨χ, -, hχV⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 n) p).mem_iff.mp (hV.mem_nhds hpV)
  obtain ⟨U, hUsub, hU, hpU⟩ := mem_nhds_iff.mp
    (Filter.Eventually.and (hV.mem_nhds hpV) χ.eventuallyEq_one)
  have hdim : Module.finrank ℝ (TangentSpace (𝓡 n) p) = n :=
    finrank_euclideanSpace_fin
  let ι : Fin n → Fin (Module.finrank ℝ (TangentSpace (𝓡 n) p)) :=
    Fin.cast hdim.symm
  let Z : Fin n → (x : M) → TangentSpace (𝓡 n) x := fun i =>
    χ.toFun • aO.aVB p (W (ι i))
  have hZ (i : Fin n) : ContMDiff (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞ (T% (Z i)) := by
    apply ContMDiffOn.smul_section_of_tsupport χ.contMDiff.contMDiffOn hV hχV
    intro x hx
    exact (aO.dlC p
      (hW (ι i)).contDiffAt hx.1).contMDiffWithinAt
  choose T hTb vNa bTd fFr using o2J hC hab F
  let Y : Fin n → ℝ → (x : M) → TangentSpace (𝓡 n) x :=
    fun i t x => T x t (Z i x)
  have hYb (i : Fin n) : Y i b = Z i := by
    funext x
    simp only [Y, hTb, ContinuousLinearMap.id_apply]
  refine ⟨U, Y, hU, hpU, ?_, ?_⟩
  · intro i
    apply vNc hab F (Y i)
    · simpa only [hYb] using hZ i
    · intro x t ht
      exact vNa x t ht (Z i x)
  · intro t ht x hx i j
    rw [bTd x t ht]
    have hxV : x ∈ V := (hUsub hx).1
    have hχx : χ x = 1 := (hUsub hx).2
    have hPi (l : Fin n) :
        P ⟨x, hxV⟩ ((F.metric b).orthonormalBasis p (ι l)) = Z l x := by
      rw [hP]
      simp [Z, hχx]
    rw [← hPi i, ← hPi j]
    change inner ℝ (P ⟨x, hxV⟩ _) (P ⟨x, hxV⟩ _) = _
    rw [(P ⟨x, hxV⟩).inner_map_map]
    simp only [OrthonormalBasis.inner_eq_ite, ι, Fin.cast_inj]
theorem vNd (hab : a < b) (F : bY n M (Icc a b))
    (X Y : ℝ → (x : M) → TangentSpace (𝓡 n) x)
    (hX : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 n))
      ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞
      (fun q : ℝ × M => TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) q.2 (X q.1 q.2))
      (Icc a b ×ˢ univ))
    (hY : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 n))
      ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞
      (fun q : ℝ × M => TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) q.2 (Y q.1 q.2))
      (Icc a b ×ˢ univ)) :
    ContinuousOn (fun q : ℝ × M =>
      (F.connection q.1).e4 q.2 (X q.1 q.2) (Y q.1 q.2)) (Icc a b ×ˢ univ) := by
  have h : ContinuousOn (fun q : ℝ × M => (F.metric q.1).inner q.2
      (bC2 F q.2 q.1 (X q.1 q.2)) (Y q.1 q.2)) (Icc a b ×ˢ univ) := by
    intro q hq
    have hRX := (ij4 hab F q hq).clm_bundle_apply (hX q hq)
    have hpair := (F.smooth q hq).clm_bundle_apply₂
      (F₃ := ℝ) (E₃ := fun _ : M => ℝ) hRX (hY q hq)
    exact (contMDiffWithinAt_totalSpace.mp hpair).2.continuousWithinAt
  apply h.congr
  intro q hq
  exact (gAK hab F q.2 hq.1 _ _).symm
theorem vNe [T2Space M]
    (hC : ai0.{u}) (hab : a < b)
    (F : bY n M (Icc a b)) {k : ℕ} (hk : k ≤ n) :
    ContinuousOn (fun q : ℝ × M => cBe (F.connection q.1) k q.2)
      (Icc a b ×ˢ univ) := by
  classical
  rintro ⟨t, p⟩ ⟨ht, _⟩
  obtain ⟨U, Y, hU, hpU, hY, hpair⟩ :=
    vM9 hC hab F p
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let c : (ℝ × M) → Fin n → Fin n → ℝ := fun q i j =>
    (F.connection q.1).e4 q.2 (Y i q.1 q.2) (Y j q.1 q.2)
  have hc (i j : Fin n) : ContinuousOn (fun q => c q i j) (Icc a b ×ˢ univ) :=
    vNd hab F (Y i) (Y j) (hY i) (hY j)
  let A := fun q => Poincare.bY.Splitting.fiM e (c q)
  have hA : ContinuousOn A (Icc a b ×ˢ univ) :=
    Poincare.bY.Splitting.vM8 e c hc
  have hkE : k ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    simpa only [finrank_euclideanSpace_fin] using hk
  have hcont := (Poincare.bY.Splitting.vLC hkE).comp_continuousOn hA
  have heq (q : ℝ × M) (htq : q.1 ∈ Icc a b) (hxq : q.2 ∈ U) :
      cBe (F.connection q.1) k q.2 =
        Poincare.bY.Splitting.doI k (A q) := by
    let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
      ⟨(F.metric q.1).toRiemannianMetric⟩
    let : FiniteDimensional ℝ (TangentSpace (𝓡 n) q.2) :=
      VectorBundle.finiteDimensional ℝ (EuclideanSpace ℝ (Fin n))
        (TangentSpace (𝓡 n) : M → Type _) q.2
    obtain ⟨P, hP⟩ := kV1 e
      (fun i => Y i q.1 q.2)
      (by intro i j; exact (hpair q.1 htq q.2 hxq i j).trans (e.inner_eq_ite i j).symm)
      (by rfl)
    symm
    apply Poincare.bY.Splitting.vM4 k (A q)
      (cRY (F.connection q.1) q.2) P
    apply Poincare.bY.Splitting.vM7
    intro i j
    rw [hP, hP]
    exact (eRa (F.connection q.1) q.2 _ _).symm
  apply (hcont (t, p) ⟨ht, mem_univ p⟩).congr_of_eventuallyEq_of_mem _ ⟨ht, mem_univ p⟩
  have hUnhds : ∀ᶠ q : ℝ × M in 𝓝 (t, p), q.2 ∈ U :=
    continuousAt_snd.preimage_mem_nhds (hU.mem_nhds hpU)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hUnhds] with q hq hqU
  exact heq q hq.1 hqU
theorem o24 [T2Space M]
    (hC : ai0.{u}) (hab : a < b)
    (F : bY n M (Icc a b)) {k : ℕ} (hk : k ≤ n) :
    ContinuousOn (fun q : M × ℝ => cBe (F.connection q.2) k q.1)
      (univ ×ˢ Icc a b) := by
  have hs : ContinuousOn (Prod.swap : M × ℝ → ℝ × M) (univ ×ˢ Icc a b) :=
    continuous_swap.continuousOn
  have hm : MapsTo (Prod.swap : M × ℝ → ℝ × M)
      (univ ×ˢ Icc a b) (Icc a b ×ˢ univ) := fun q hq => ⟨hq.2, hq.1⟩
  have h := (vNe hC hab F hk).comp hs hm
  simpa only [Function.comp_def, Prod.swap] using h
end PoincareMT.bY.Splitting
end
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
theorem x8G
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} {n : ℕ} [Nonempty (Fin n)]
    (f : ContinuousMap X Y) (h : f x = y) :
    aBg (n := n) f h
        (1 : HomotopyGroup.Pi n X x) = 1 := by
  rw [HomotopyGroup.one_def]
  apply congrArg Quotient.mk'
  apply GenLoop.ext
  intro z
  change f x = y
  exact h
theorem l6z
    {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {x : X} {y : Y} {z : Z} {n : ℕ}
    (f : ContinuousMap X Y) (g : ContinuousMap Y Z)
    (h : f x = y) (k : g y = z) (a : HomotopyGroup.Pi n X x) :
    aBg (n := n) g k
        (aBg (n := n) f h a) =
      aBg (n := n) (g.comp f) ((congrArg g h).trans k) a := by
  induction a using Quotient.inductionOn with
  | h a =>
    apply congrArg Quotient.mk'
    apply GenLoop.ext
    intro q
    rfl
theorem x8H
    {X : Type u} [TopologicalSpace X] {x : X} {n : ℕ}
    (a : HomotopyGroup.Pi n X x) :
    aBg (n := n) (ContinuousMap.id X) rfl a = a := by
  induction a using Quotient.inductionOn with
  | h a =>
    apply congrArg Quotient.mk'
    apply GenLoop.ext
    intro q
    rfl
theorem l6A
    {X : Type u} [TopologicalSpace X] {x : X} {n : ℕ}
    (f : ContinuousMap X X) (hfx : f x = x)
    (hfun : f = ContinuousMap.id X) (a : HomotopyGroup.Pi n X x) :
    aBg (n := n) f hfx a = a := by
  subst f
  exact x8H a
theorem x8I
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} (f : ContinuousMap X Y) (g : ContinuousMap Y X)
    (h : f x = y) (hgf : g y = x)
    (jW9 : g.comp f = ContinuousMap.id X)
    (l6B : f.comp g = ContinuousMap.id Y) :
    Function.Bijective (aBg (n := 3) f h) := by
  constructor
  · intro a b hab
    have ddZ := congrArg
      (aBg (n := 3) g hgf) hab
    have x8J := l6z f g h hgf a
    have x8K := l6z f g h hgf b
    have x8L :
        aBg (n := 3) (g.comp f)
            ((congrArg g h).trans hgf) a =
          aBg (n := 3) (g.comp f)
            ((congrArg g h).trans hgf) b := by
      exact x8J.symm.trans (ddZ.trans x8K)
    calc
      a = aBg (n := 3) (g.comp f)
          ((congrArg g h).trans hgf) a :=
        (l6A (g.comp f)
          ((congrArg g h).trans hgf) jW9 a).symm
      _ = aBg (n := 3) (g.comp f)
          ((congrArg g h).trans hgf) b := x8L
      _ = b := l6A (g.comp f)
        ((congrArg g h).trans hgf) jW9 b
  · intro b
    refine ⟨aBg (n := 3) g hgf b, ?_⟩
    have ddZ := l6z g f hgf h b
    have x8M :
        aBg (n := 3) (f.comp g)
            ((congrArg f hgf).trans h) b = b := by
      exact l6A (f.comp g)
        ((congrArg f hgf).trans h) l6B b
    exact ddZ.trans x8M
theorem x8N
    {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) A]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) B]
    [IsManifold (𝓡 3) ∞ A] [IsManifold (𝓡 3) ∞ B]
    (f : Diffeomorph (𝓡 3) (𝓡 3) A B ∞) (x : A) :
    Function.Bijective
      (aBg (n := 3)
        (bAt f) (rfl : f x = f x)) := by
  let fc : ContinuousMap A B := bAt f
  let gc : ContinuousMap B A := bAt f.symm
  have hgf : gc (fc x) = x := by
    exact f.left_inv x
  have jW9 : gc.comp fc = ContinuousMap.id A := by
    ext z
    exact f.left_inv z
  have l6B : fc.comp gc = ContinuousMap.id B := by
    ext z
    exact f.right_inv z
  exact x8I
    fc gc (rfl : fc x = fc x) hgf jW9 l6B
theorem pUJ
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} (f : ContinuousMap X Y) (h : f x = y)
    (hf : Function.Bijective
      (aBg (n := 3) f h))
    {a : HomotopyGroup.Pi 3 X x} (ha : a ≠ 1) :
    aBg (n := 3) f h a ≠ 1 := by
  intro h1
  apply ha
  apply hf.1
  rw [x8G f h]
  exact h1
theorem x8O
    {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) A]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) B]
    [IsManifold (𝓡 3) ∞ A] [IsManifold (𝓡 3) ∞ B]
    (f : Diffeomorph (𝓡 3) (𝓡 3) A B ∞) (x : A)
    (T : bfF B 3)
    {y : B} (p : Path (bAt f x) y)
    {alpha : HomotopyGroup.Pi 3 A x} (ha : alpha ≠ 1) :
    bfF.map T p
      (aBg (n := 3)
        (bAt f) (rfl : f x = f x) alpha) ≠ 1 := by
  have hbij := x8N f x
  have hfa := pUJ
    (bAt f) (rfl : f x = f x) hbij ha
  intro hzero
  have hinv := congrArg
    (bfF.map T p.symm) hzero
  have wL :
      bfF.map T p.symm
        (bfF.map T p
          (aBg (n := 3)
            (bAt f) (rfl : f x = f x) alpha)) =
        aBg (n := 3)
          (bAt f) (rfl : f x = f x) alpha :=
    T.esy p _
  have hone :
      bfF.map T p.symm (1 : HomotopyGroup.Pi 3 B y) = 1 :=
    T.map_one p.symm
  apply hfa
  rw [wL] at hinv
  rw [hone] at hinv
  exact hinv
theorem x8P
    {g₀ : k5}
    (D : ayb.{u} g₀)
    (W : aFb D.flow)
    {T : ℝ} (P : aMw D.flow T W)
    (K : aO9 D)
    (C : aRf D K)
    (H : aUv D W P K C)
    (B : aGH) :
    Nonempty (baw D W P K C H B) := by
  classical
  let output := fun (S : Set.Icc (0 : ℝ) T)
      (hS : S.1 ∈ D.flow.lG)
      (hpost : Nonempty (D.flow.slice S.1).carrier) =>
    fun hdelta : D.flow.parameters.delta S.1 <
        bST D.flow.aj5 =>
      fun hh : D.flow.parameters.h S.1 <
        bSU D.flow.aj5 =>
        (Classical.choice (C.transport S.1 hS
          (H.aEw S hS hpost) hdelta hh)).val
  refine ⟨{
    cH3 := output,
    x77 := ?_,
    x78 := ?_,
    x79 := ?_ }⟩
  · intro S hS hpost hdelta hh
    rfl
  · intro S hS hpost hdelta hh alpha ha
    exact pUJ
      (output S hS hpost hdelta hh).comparison.map
      (output S hS hpost hdelta hh).comparison.based
      (output S hS hpost hdelta hh).lkl ha
  · intro a b hab hdisjoint alpha ha y p
    exact x8O
      (P.bhi a b hab hdisjoint)
      (P.component a).basepoint (B.transport 3) p ha
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff ContinuousMap
universe u
namespace PoincareMT
theorem x8X
    (P02 : bLV.{u})
    {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [SimplyConnectedSpace M] (f : aZ → M) (hf : Continuous f) :
    aFp f := by
  obtain ⟨O⟩ := P02 (M := M)
  obtain ⟨e⟩ := O.icN
  let F : ContinuousMap aZ M := ⟨f, hf⟩
  have hpi (y : aBi) : Subsingleton (HomotopyGroup.Pi 2 aBi y) :=
    Proofs.M02.fZx (N := Fin 2) (by simp) y
  have aag := Proofs.M02.Topology.fos
    1 hpi (e.toFun.comp F)
  obtain ⟨y, hy⟩ := aag.comp_right e.invFun
  refine ⟨hf, y, ?_⟩
  exact (ContinuousMap.Homotopic.comp e.left_inv.symm (.refl F)).trans hy
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.je
variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T3Space M]
  {g : RiemannianMetric 3 M} (N : nJ g)
theorem xFs {c d b : ℝ}
    (hc : -N.epsilon⁻¹ < c) (hcd : c < d) (hdb : d < b)
    (hb : b < N.epsilon⁻¹) {o : M} (ho : o ∈ N.vQ)
    (q : aZ) :
    ENNReal.ofReal ((b - d) * N.j9.scale / 2) ≤
      adk g N.carrier o (N.j9.cO (q, b)) := by
  have hA : 0 < 2 / N.j9.scale := div_pos (by norm_num) N.j9.iO
  have cW : N.j9.cO (q, b) ∈ frontier (N.awn b) := by
    rw [N.iry (hc.trans (hcd.trans hdb)) hb]
    exact mem_image_of_mem _ ⟨mem_univ _, rfl⟩
  apply le_sInf
  rintro L ⟨gamma, kN, hstart, ax8, hmem, rfl⟩
  have avZ := N.pul hc hcd hdb hb zero_le_one kN
    (fun s hs => hmem (mem_image_of_mem gamma hs)) (hstart.symm ▸ ho)
    (ax8.symm ▸ cW)
  have h := (ENNReal.div_le_iff' (ENNReal.ofReal_pos.mpr hA).ne'
    ENNReal.ofReal_ne_top).mpr avZ
  rw [← ENNReal.ofReal_div_of_pos hA] at h
  have heq : (b - d) * N.j9.scale / 2 = (b - d) / (2 / N.j9.scale) := by
    field_simp [N.j9.iO.ne']
  rw [heq]
  exact h
private theorem xFt :
    aem g N.connection N.carrier ^ (-1 / 2 : ℝ) ≤ N.j9.scale := by
  have hc : N.j9.center ∈ N.carrier :=
    N.aoh (N.j9.abQ N.j9.aay)
  obtain ⟨k, _, hratio⟩ := N.aKj
  have hbounded : BddAbove (range (fun z : N.carrier => N.connection.aF z)) :=
    ⟨k * N.connection.aF N.j9.center, by
      rintro _ ⟨z, rfl⟩
      exact hratio _ hc z z.2⟩
  have hle : N.connection.aF N.j9.center ≤
      aem g N.connection N.carrier :=
    le_csSup hbounded ⟨⟨N.j9.center, hc⟩, rfl⟩
  have hpow := Real.rpow_le_rpow_of_nonpos (N.ahx _ hc) hle
    (by norm_num : (-1 / 2 : ℝ) ≤ 0)
  rw [N.j9.aye, N.baK]
  exact hpow
theorem xFu :
    (3 / 4 : ℝ) * N.epsilon⁻¹ < N.aan := by
  have he : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  let c := -(7 / 8 : ℝ) * N.epsilon⁻¹
  let d := -(3 / 4 : ℝ) * N.epsilon⁻¹
  let b := (3 / 4 : ℝ) * N.epsilon⁻¹
  have hc : -N.epsilon⁻¹ < c := by dsimp [c]; linarith
  have hcd : c < d := by dsimp [c, d]; linarith
  have hdb : d < b := by dsimp [d, b]; linarith
  have hb : b < N.epsilon⁻¹ := by dsimp [b]; linarith
  obtain ⟨o, ho⟩ := N.aA1
  have hoc := interior_subset (N.ar6 ▸ ho)
  let q := (N.j9.dD N.j9.center).1
  have hz : b ∈ Ioo (-N.j9.epsilon⁻¹) N.j9.epsilon⁻¹ := by
    rw [N.afa]
    exact ⟨hc.trans (hcd.trans hdb), hb⟩
  have hxc : N.j9.cO (q, b) ∈ N.carrier :=
    N.aoh (N.j9.a4z hz)
  have hdist := xFs N hc hcd hdb hb hoc q
  have hdiam := hdist.trans (gFt
    ((PoincareMT.nJ.brh.a3e N) hoc) hxc)
  have j4 : aog g N.carrier <
      ENNReal.ofReal (N.aan * N.j9.scale) :=
    N.aPT.trans_le (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (xFt N) N.axN.le))
  have hreal := (ENNReal.ofReal_lt_ofReal_iff
    (mul_pos N.axN N.j9.iO)).mp (hdiam.trans_lt j4)
  dsimp [b, d] at hreal
  nlinarith [N.j9.iO]
theorem xFv (cQ : N.epsilon ≤ 1 / 1200) :
    (900 : ℝ) < N.aan := by
  have hinv : (1200 : ℝ) ≤ N.epsilon⁻¹ := by
    have h := inv_anti₀ N.epsilon_pos cQ
    norm_num at h
    exact h
  have h := xFu N
  linarith
end PoincareMT.je
end
section
open Set
open scoped Manifold ContDiff Bundle BigOperators Topology
universe u
namespace PoincareMT.aKp
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
private theorem g94 (D : aO g)
    (c : ℝ) (f : M → ℝ) (x : M) :
    D.gradient (fun y => c * f y) x = c • D.gradient f x := by
  apply (g.akx x).injective
  ext v
  rw [D.aha, bsq]
  simp only [map_smul, smul_apply, smul_eq_mul, D.aha]
theorem lVU (D : aO g)
    (hD : D.adt) (hR : ∀ x, 0 < D.aF x) (p : ℝ) :
    ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y =>
      (D.z6 y - D.aF y ^ 2 / 3) / D.aF y ^ p) := by
  have hRs := hD.atH
  have hSs := bY.eUM D hD
  have hc : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun _ : M => (1 / 3 : ℝ)) :=
    contMDiff_const
  have hDs : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun y => D.z6 y - D.aF y ^ 2 / 3) := by
    simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, div_eq_mul_inv,
      one_mul, mul_comm] using hSs.sub (hc.smul (hRs.pow 2))
  exact hDs.div₀ (iuW hRs hR p)
    (fun y => (Real.rpow_pos_of_pos (hR y) p).ne')
theorem xm7 (D : aO g)
    (hD : D.adt) (hR : ∀ y, 0 < D.aF y)
    (p : ℝ) {x : M}
    (aqb : D.gradient (fun y =>
      (D.z6 y - D.aF y ^ 2 / 3) / D.aF y ^ p) x = 0) :
    (p * (D.z6 x - D.aF x ^ 2 / 3) / D.aF x +
        2 * D.aF x / 3) ^ 2 *
      g.inner x (D.gradient D.aF x) (D.gradient D.aF x) ≤
      4 * D.z6 x *
        (∑ k, ∑ i, ∑ j,
          (D.j7 D.v9 x
            ![g.orthonormalBasis x k, g.orthonormalBasis x i, g.orthonormalBasis x j]) ^ 2) := by
  let R := D.aF
  let q := fun y => (D.z6 y - R y ^ 2 / 3) / R y ^ p
  have hRs := hD.atH
  have hPs := iuW hRs hR p
  have hqs := lVU D hD hR p
  have hc : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun _ : M => (1 / 3 : ℝ)) :=
    contMDiff_const
  have hid : (fun y => q y * R y ^ p + (1 / 3 : ℝ) * (R y * R y)) =
      D.z6 := by
    funext y
    dsimp only [q]
    rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos (hR y) p).ne']
    ring
  have oR : D.gradient D.z6 x =
      (p * (D.z6 x - R x ^ 2 / 3) / R x + 2 * R x / 3) •
        D.gradient R x := by
    have h := D.e8U ((hqs.mul hPs x).mdifferentiableAt (by simp))
      ((hc.smul (hRs.mul hRs) x).mdifferentiableAt (by simp))
    change D.gradient (fun y => q y * R y ^ p + (1 / 3 : ℝ) * (R y * R y)) x =
      D.gradient (fun y => q y * R y ^ p) x +
        D.gradient (fun y => (1 / 3 : ℝ) * (R y * R y)) x at h
    rw [hid, D.biq ((hqs x).mdifferentiableAt (by simp))
      ((hPs x).mdifferentiableAt (by simp)), aqb, smul_zero, add_zero,
      lVV D hRs hR p, g94,
      D.biq ((hRs x).mdifferentiableAt (by simp))
        ((hRs x).mdifferentiableAt (by simp))] at h
    rw [h]
    simp only [smul_smul, ← add_smul]
    congr 1
    dsimp only [R]
    rw [Real.rpow_sub_one (hR x).ne']
    field_simp [(hR x).ne', (Real.rpow_pos_of_pos (hR x) p).ne']
    ring
  have hnorm : g.inner x (D.gradient D.z6 x) (D.gradient D.z6 x) =
      (p * (D.z6 x - R x ^ 2 / 3) / R x + 2 * R x / 3) ^ 2 *
        g.inner x (D.gradient R x) (D.gradient R x) := by
    rw [oR]
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  have hpair : g.aHk D.v9 D.v9 = D.z6 := by
    funext y
    simp only [RiemannianMetric.aHk, aO.z6,
      aO.v9, Matrix.cons_val_zero, Matrix.cons_val_one, pow_two]
  have hK := D.jkz hD.2.1 x
  dsimp only at hK
  rw [hpair, hnorm] at hK
  simpa only [RiemannianMetric.aZr, ← pow_two] using hK
private theorem xm8 {R S A G C U Lr Ls Lq dq p : ℝ}
    (hR : 0 < R) (hU : 0 < U) (hD : 0 ≤ S - R ^ 2 / 3) (hG : 0 ≤ G)
    (hp : 1 ≤ p) (hp' : p ≤ 2)
    (hK : (p * (S - R ^ 2 / 3) / R + 2 * R / 3) ^ 2 * G ≤ 4 * S * A)
    (a2z : (2 - p) * S * (S - R ^ 2 / 3) - (2 * S ^ 2 - 2 * R * C) ≤ 0)
    (hLq : Lq ≤ 0)
    (oD : Ls - (2 / 3) * (R * Lr + G) =
      p * (S - R ^ 2 / 3) / R * Lr +
        p * (p - 1) * (S - R ^ 2 / 3) / R ^ 2 * G + U * Lq)
    (htime : dq * U + p * (S - R ^ 2 / 3) / R * (Lr + 2 * S) =
      Ls - 2 * A + 4 * C - (2 / 3) * R * (Lr + 2 * S)) : dq ≤ 0 := by
  have oR := xm9 hR hD hG hp hp' hK
  have hid : 4 * C - (4 / 3) * R * S - 2 * p * (S - R ^ 2 / 3) * S / R =
      2 * ((2 - p) * S * (S - R ^ 2 / 3) - (2 * S ^ 2 - 2 * R * C)) / R := by
    field_simp [hR.ne']
    ring
  have hr : 4 * C - (4 / 3) * R * S - 2 * p * (S - R ^ 2 / 3) * S / R ≤ 0 := by
    rw [hid]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) a2z)
      hR.le
  have hL := mul_nonpos_of_nonneg_of_nonpos hU.le hLq
  have hmul : dq * U ≤ 0 := by
    simp only [div_eq_mul_inv] at htime oD oR hr
    nlinarith only [htime, oD, oR, hr, hL]
  exact nonpos_of_mul_nonpos_left hmul hU
theorem xna
    (hC : kD.{u}) {J : Set ℝ} (F : bY n M J)
    {t : ℝ} (ht : t ∈ interior J) (x : M)
    (hR : 0 < (F.connection t).aF x) (p : ℝ) :
    DifferentiableAt ℝ (fun s =>
      ((F.connection s).z6 x - (F.connection s).aF x ^ 2 / 3) /
        (F.connection s).aF x ^ p) t := by
  have hdR := (hC.ay4 n M J F t (interior_subset ht) x).hasDerivAt
    (mem_interior_iff_mem_nhds.mp ht)
  have hdS := F.iuX hC ht x
  exact ((hdS.sub ((hdR.pow 2).div_const 3)).div
    (hdR.rpow_const (Or.inl hR.ne')) (Real.rpow_pos_of_pos hR p).ne').differentiableAt
theorem xnb
    (hC : kD.{u}) {J : Set ℝ} (F : bY n M J)
    {t : ℝ} (ht : t ∈ interior J)
    (hR : ∀ y, 0 < (F.connection t).aF y)
    {p : ℝ} (hp : 1 ≤ p) (hp' : p ≤ 2) {x : M}
    (aDz : 0 ≤ (F.connection t).z6 x - (F.connection t).aF x ^ 2 / 3)
    (a2z :
      let D := F.connection t
      let b := (F.metric t).orthonormalBasis x
      (2 - p) * D.z6 x * (D.z6 x - D.aF x ^ 2 / 3) -
        (2 * D.z6 x ^ 2 - 2 * D.aF x *
          (∑ i, ∑ j, D.e4 x (b i) (b j) *
            (∑ a, ∑ c, D.jW x (b i) (b a) (b j) (b c) *
              D.e4 x (b a) (b c)))) ≤ 0)
    (hmax : IsLocalMax (fun y =>
      ((F.connection t).z6 y - (F.connection t).aF y ^ 2 / 3) /
        (F.connection t).aF y ^ p) x) :
    deriv (fun s =>
      ((F.connection s).z6 x - (F.connection s).aF x ^ 2 / 3) /
        (F.connection s).aF x ^ p) t ≤ 0 := by
  let D := F.connection t
  let R := D.aF
  let S := D.z6
  let b := (F.metric t).orthonormalBasis x
  let A := ∑ k, ∑ i, ∑ j,
    (D.j7 D.v9 x ![b k, b i, b j]) ^ 2
  let C := ∑ i, ∑ j, D.e4 x (b i) (b j) *
    (∑ a, ∑ c, D.jW x (b i) (b a) (b j) (b c) * D.e4 x (b a) (b c))
  let G := (F.metric t).inner x (D.gradient R x) (D.gradient R x)
  let U := R x ^ p
  let q := fun s y =>
    ((F.connection s).z6 y - (F.connection s).aF y ^ 2 / 3) /
      (F.connection s).aF y ^ p
  have hD := hC.acO n M (F.metric t) D
  have hRs := hD.atH
  have hSs := bY.eUM D hD
  have hPs := iuW hRs hR p
  have hqs : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (q t) :=
    lVU D hD hR p
  have aqb : D.gradient (q t) x = 0 := by
    simp only [aO.gradient,
      aO.e9w hqs hmax, map_zero]
  have hLq := D.laplacian_nonpos_of_isLocalMax hqs hmax
  have hK := xm7 D hD hR p aqb
  have hG : 0 ≤ G := by
    let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
      ⟨(F.metric t).toRiemannianMetric⟩
    change 0 ≤ inner ℝ (D.gradient R x) (D.gradient R x)
    exact real_inner_self_nonneg
  have hU : 0 < U := Real.rpow_pos_of_pos (hR x) p
  have hRx : 0 < R x := hR x
  have hUne : R x ^ p ≠ 0 := hU.ne'
  have jnR : q t x * (p * R x ^ (p - 1)) = p * (S x - R x ^ 2 / 3) / R x := by
    change (S x - R x ^ 2 / 3) / R x ^ p * (p * R x ^ (p - 1)) = _
    rw [Real.rpow_sub_one hRx.ne']
    field_simp [hRx.ne', hUne]
  have xnc : q t x * (p * (p - 1) * R x ^ (p - 2)) =
      p * (p - 1) * (S x - R x ^ 2 / 3) / R x ^ 2 := by
    change (S x - R x ^ 2 / 3) / R x ^ p * (p * (p - 1) * R x ^ (p - 2)) = _
    rw [Real.rpow_sub hRx p 2, Real.rpow_two]
    field_simp [hRx.ne', hUne]
  have hc : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun _ : M => (1 / 3 : ℝ)) :=
    contMDiff_const
  have hR2 : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => (1 / 3 : ℝ) * R y ^ 2) :=
    hc.smul (hRs.pow 2)
  have hprod : (fun y => q t y * R y ^ p) = fun y => S y - (1 / 3 : ℝ) * R y ^ 2 := by
    funext y
    change (S y - R y ^ 2 / 3) / R y ^ p * R y ^ p = _
    rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos (hR y) p).ne']
    ring
  have oD : D.laplacian S x - (2 / 3) * (R x * D.laplacian R x + G) =
      p * (S x - R x ^ 2 / 3) / R x * D.laplacian R x +
        p * (p - 1) * (S x - R x ^ 2 / 3) / R x ^ 2 * G +
          U * D.laplacian (q t) x := by
    have h := D.eH4 hqs hPs x
    change D.laplacian (fun y => q t y * R y ^ p) x =
      q t x * D.laplacian (fun y => R y ^ p) x +
        U * D.laplacian (q t) x +
        2 * (F.metric t).inner x (D.gradient (q t) x)
          (D.gradient (fun y => R y ^ p) x) at h
    rw [hprod, D.laplacian_sub hSs hR2,
      D.beZ, D.g8s hRs,
      xnd D hRs hR p, aqb] at h
    simp only [map_zero, zero_apply, mul_zero, add_zero] at h
    change D.laplacian S x - (1 / 3) * (2 * R x * D.laplacian R x + 2 * G) =
      q t x * (p * R x ^ (p - 1) * D.laplacian R x +
        p * (p - 1) * R x ^ (p - 2) * G) + U * D.laplacian (q t) x at h
    linear_combination h + (D.laplacian R x) * jnR + G * xnc
  have hdR := (hC.ay4 n M J F t (interior_subset ht) x).hasDerivAt
    (mem_interior_iff_mem_nhds.mp ht)
  change HasDerivAt (fun s => (F.connection s).aF x)
    (D.laplacian R x + 2 * S x) t at hdR
  have hdS := F.iuX hC ht x
  change HasDerivAt (fun s => (F.connection s).z6 x)
    (D.laplacian S x - 2 * A + 4 * C) t at hdS
  have hdP := hdR.rpow_const (p := p) (Or.inl (hR x).ne')
  have hdq := (hdS.sub ((hdR.pow 2).div_const 3)).div hdP hU.ne'
  change HasDerivAt (fun s => q s x) _ t at hdq
  have htime : deriv (fun s => q s x) t * U +
      p * (S x - R x ^ 2 / 3) / R x * (D.laplacian R x + 2 * S x) =
      D.laplacian S x - 2 * A + 4 * C - (2 / 3) * R x * (D.laplacian R x + 2 * S x) := by
    rw [hdq.deriv]
    norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.sub_apply, Pi.pow_apply]
    change (((D.laplacian S x - 2 * A + 4 * C -
      (2 * R x * (D.laplacian R x + 2 * S x)) / 3) * R x ^ p -
        (S x - R x ^ 2 / 3) * ((D.laplacian R x + 2 * S x) * p * R x ^ (p - 1))) /
          (R x ^ p) ^ 2) * R x ^ p + _ = _
    rw [Real.rpow_sub_one hRx.ne']
    field_simp [hRx.ne', hUne]
    ring
  exact xm8 (hR x) hU aDz hG hp hp' hK a2z hLq oD htime
end PoincareMT.aKp
end
section
set_option backward.isDefEq.respectTransparency true
open Set
universe u
namespace PoincareMT.Proofs.je
theorem xJg {F : kW.{u}}
    {W : al9 F} (H : apc W)
    {J : Set ℝ} {k t Q tau rho B : ℝ}
    (volume : cu2 F J k (fun _ _ => True))
    (htJ : t ∈ J) (ht : t ∈ H.generalized.interval)
    (hQ : 0 < Q) (jD : 0 < rho) (htime : rho ^ 2 ≤ tau)
    (hbound : B ≤ rho⁻¹ ^ 2) (cQ : rho / Real.sqrt Q ≤ F.parameters.epsilon)
    (x : (H.generalized.slice t).carrier)
    (e : rJ F (F.slice t) t Q (Icc (-tau) 0)
      ((F.metric t).ball (H.history.forward t ht x) (rho / Real.sqrt Q)))
    (hbase : ∀ h y, y ∈ (F.metric t).ball (H.history.forward t ht x)
        (rho / Real.sqrt Q) → HEq (e.forward 0 h y) y)
    (kq : ∀ s hs y, y ∈ (F.metric t).ball (H.history.forward t ht x)
        (rho / Real.sqrt Q) →
      (F.connection (t + s / Q)).iQ (e.forward s hs y) ≤ B * Q) :
    ENNReal.ofReal ((k * rho ^ 3) / (Real.sqrt Q) ^ 3) ≤
      m7 (H.generalized.metric t)
        ((H.generalized.metric t).ball x (rho / Real.sqrt Q)) := by
  obtain ⟨test, based, curvature, regular⟩ :=
    xLI hQ jD htime hbound (H.history.forward t ht x)
      e hbase kq
  have hr : 0 < rho / Real.sqrt Q := div_pos jD (Real.sqrt_pos.mpr hQ)
  have hzero : (0 : ℝ) ∈ Icc (-(rho / Real.sqrt Q) ^ 2) 0 :=
    ⟨neg_nonpos.mpr (sq_nonneg _), le_rfl⟩
  have htF : t ∈ F.vO := by
    simpa only [zero_div, add_zero] using test.afN (mem_image_of_mem _ hzero)
  rw [H.pGc t ht x _ regular]
  simpa only [div_pow, mul_div_assoc] using
    volume t htJ htF (H.history.forward t ht x) trivial _ hr cQ test based curvature
end PoincareMT.Proofs.je
end
section
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.je
theorem xoH
    {n : ℕ} {M : Type*} [TopologicalSpace M] [T3Space M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (hg : mC g)
    (V : (x : M) → TangentSpace (𝓡 n) x)
    (hV : ContMDiff (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% V))
    (hunit : ∀ x, g.inner x (V x) (V x) = 1) :
    ∃ dQ : ℝ → M → M,
      (∀ x, dQ 0 x = x) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞
        (fun tx : ℝ × M => dQ tx.1 tx.2) ∧
      (∀ x, IsMIntegralCurve (fun t => dQ t x) V) ∧
      ∀ s t x, dQ (s + t) x = dQ s (dQ t x) := by
  have hX : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 n)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun tx : ℝ × M => (⟨tx.2, V tx.2⟩ : TangentBundle (𝓡 n) M))
      ((univ : Set ℝ) ×ˢ univ) :=
    (hV.comp contMDiff_snd).contMDiffOn
  have abP (x : M) (a b : ℝ) (hs : (0 : ℝ) ∈ Icc a b)
      (_ : Icc a b ⊆ (univ : Set ℝ)) :=
    g.nX1 hg x x
      (X := fun _ => V) hs (show 0 ≤ (1 : ℝ) by norm_num)
      (fun _ _ y => by
        simp only [RiemannianMetric.cV, hunit, Real.sqrt_one, one_mul]
        exact le_add_of_nonneg_right ENNReal.toReal_nonneg)
  obtain ⟨Psi, hzero, aMq⟩ :=
    Poincare.Manifold.nLI
      isOpen_univ (convex_univ : Convex ℝ (univ : Set ℝ)) hX (mem_univ (0 : ℝ)) abP
  let dQ : ℝ → M → M := fun t x => Psi (t, x)
  have aak (x : M) : IsMIntegralCurve (fun t => dQ t x) V :=
    fun t => aMq.orbit x (mem_univ x) t (mem_univ t)
  have hsmooth : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞
      (fun tx : ℝ × M => dQ tx.1 tx.2) := by
    apply contMDiffOn_univ.mp
    simpa only [univ_prod_univ] using aMq.smooth
  refine ⟨dQ, hzero, hsmooth, aak, ?_⟩
  intro s t x
  have heq := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless
    (hV.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp))
    ((aak x).comp_add t) (aak (dQ t x)) (t₀ := 0)
    (by simpa only [Function.comp_apply, zero_add] using (hzero (dQ t x)).symm)
  exact congrFun heq s
end PoincareMT.je
end
section
open Set TopologicalSpace
open scoped Manifold ContDiff Topology
namespace PoincareMT.je
theorem xrI
    {n : ℕ} {ι : Type*} {P : ι → Type*} {N : Type*}
    [∀ i, TopologicalSpace (P i)] [TopologicalSpace N]
    [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (P i)]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [∀ i, IsManifold (𝓡 n) ∞ (P i)] [IsManifold (𝓡 n) ∞ N]
    (tau : ι → ℝ) (kB : ∀ i, 0 < tau i)
    (F : ∀ i, bY n (P i) (Icc (-tau i) 0))
    (q : ∀ i, P i → N)
    (hq : ∀ i, IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (q i))
    (hcover : ∀ y, ∃ i x, q i x = y)
    (hinv : ∀ i j t, t ∈ Icc (-tau i) 0 → t ∈ Icc (-tau j) 0 →
      ∀ (x : P i) (y : P j), q i x = q j y →
      ∀ (a b : TangentSpace (𝓡 n) x) (c d : TangentSpace (𝓡 n) y),
        mfderiv (𝓡 n) (𝓡 n) (q i) x a = mfderiv (𝓡 n) (𝓡 n) (q j) y c →
        mfderiv (𝓡 n) (𝓡 n) (q i) x b = mfderiv (𝓡 n) (𝓡 n) (q j) y d →
        ((F i).metric t).inner x a b = ((F j).metric t).inner y c d)
    (g0 : RiemannianMetric n N)
    (yP : ∀ i (x : P i) (a b : TangentSpace (𝓡 n) x),
      ((F i).metric 0).inner x a b = g0.inner (q i x)
        (mfderiv (𝓡 n) (𝓡 n) (q i) x a)
        (mfderiv (𝓡 n) (𝓡 n) (q i) x b))
    (V : Opens N) (hne : (V : Set N).Nonempty)
    (hcompact : IsCompact (closure (V : Set N))) :
    ∃ s : Finset ι, s.Nonempty ∧ closure (V : Set N) ⊆ ⋃ i ∈ s, range (q i) ∧
      ∃ delta : ℝ, 0 < delta ∧ (∀ i ∈ s, delta < tau i) ∧
        ∃ G : bY n V (Icc (-delta) 0),
          G.metric 0 = g0.atF Subtype.val
            (Poincare.auM (𝓡 n) V) ∧
          ∀ t ∈ Icc (-delta) 0, ∀ i, t ∈ Icc (-tau i) 0 →
            ∀ (x : P i) (hx : q i x ∈ V) (a b : TangentSpace (𝓡 n) x),
              ((F i).metric t).inner x a b = (G.metric t).inner ⟨q i x, hx⟩
                (mfderiv (𝓡 n) (𝓡 n) (q i) x a)
                (mfderiv (𝓡 n) (𝓡 n) (q i) x b) := by
  classical
  obtain ⟨s, hs⟩ := hcompact.elim_finite_subcover (fun i => range (q i))
    (fun i => (hq i).isOpen_range) (by
      intro y _
      obtain ⟨i, x, rfl⟩ := hcover y
      exact mem_iUnion.mpr ⟨i, mem_range_self x⟩)
  have hsne : s.Nonempty := by
    obtain ⟨y, hy⟩ := hne
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hs (subset_closure hy))
    obtain ⟨hi, _⟩ := mem_iUnion.mp hi
    exact ⟨i, hi⟩
  let : Nonempty s := by
    obtain ⟨i, hi⟩ := hsne
    exact ⟨⟨i, hi⟩⟩
  let jTj : ∀ i : s,
      bY n (bT3 (q i) (hq i) V) (Icc (-tau i) 0) :=
    fun i => (F i).cAk (bT3 (q i) (hq i) V)
  have ivk : ∀ y : V, ∃ i : s,
      ∃ x : bT3 (q i) (hq i) V,
        bm8 (q i) (hq i) V x = y := by
    intro y
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hs (subset_closure y.property))
    obtain ⟨his, hi⟩ := mem_iUnion.mp hi
    obtain ⟨x, hx⟩ := hi
    have hxV : q i x ∈ V := by rw [hx]; exact y.property
    exact ⟨⟨i, his⟩, ⟨x, hxV⟩, Subtype.ext hx⟩
  obtain ⟨delta, hd, hdi, G, aLD, hpres⟩ := xrJ
    (fun i : s => tau i) (fun i => kB i) jTj
    (fun i => bm8 (q i) (hq i) V)
    (fun i => fXf (q i) (hq i) V)
    ivk (by
      intro i j t hit hjt x y hxy a b c d ha hb
      exact lWC (q i) (q j) (hq i) (hq j)
        ((F i).metric t) ((F j).metric t) (hinv i j t hit hjt) V x y hxy a b c d ha hb)
    (g0.atF Subtype.val
      (Poincare.auM (𝓡 n) V)) (by
      intro i x a b
      exact pGe (q i) (hq i) ((F i).metric 0) g0
        (yP i) V x a b)
  refine ⟨s, hsne, hs, delta, hd, (fun i hi => hdi ⟨i, hi⟩), G, aLD, ?_⟩
  intro t ht j hj x hx a b
  apply pGf (q j) (hq j) V ((F j).metric t)
    (G.metric t) ?_ x hx a b
  intro y c d
  exact xrK
    (fun i : s => (jTj i).metric t)
    (((F j).metric t).atF Subtype.val
      (Poincare.auM (𝓡 n)
        (bT3 (q j) (hq j) V)))
    (G.metric t) (fun i => bm8 (q i) (hq i) V)
    (fun i => fXf (q i) (hq i) V)
    ivk (hpres t ht) (bm8 (q j) (hq j) V) (by
      intro i y z hyz c d e f hc hd
      have hit : t ∈ Icc (-tau i) 0 :=
        ⟨(neg_le_neg (hdi i).le).trans ht.1, ht.2⟩
      exact lWC (q j) (q i) (hq j) (hq i)
        ((F j).metric t) ((F i).metric t) (hinv j i t hj hit) V
        y z hyz c d e f hc hd) y c d
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.au6
variable {g₀ : k5} {D : ayb.{u} g₀}
  {T : ℝ} {hT : T ∈ D.flow.lG}
  [Nonempty (D.flow.slice T).carrier]
  (I : dVw D T hT)
local notation "E" => D.flow.event T hT
theorem yuq : Nonempty (p10 I) := by
  classical
  have : ConnectedSpace I.parent.carrier.carrier :=
    connectedSpace_iff_univ.mpr I.parent.connected
  have : LocallyConnectedSpace I.parent.carrier.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  have hex (i : cKr I) :
      ∃ V W : Set I.parent.carrier.carrier,
        IsOpen V ∧ IsOpen W ∧ IsConnected V ∧ IsConnected W ∧
        cCM E i.1 I.parent 0 ((E).vP i.1).b9.epsilon⁻¹ ⊆ V ∧
        cCM E i.1 I.parent (-((E).vP i.1).b9.epsilon⁻¹) 0 ⊆ W ∧
        Disjoint V W ∧ V ∪ W = (ch7 E i.1 I.parent)ᶜ ∧
        frontier V = ch7 E i.1 I.parent ∧
        frontier W = ch7 E i.1 I.parent := by
    obtain ⟨hS, hSne, hU, hSU, hsplit, hN, hP, hSN, hSP⟩ :=
      jZl E i.1 I.parent
        (gKK I i.1 i.2)
    apply yus hS hSne hU hSU hsplit hN hP hSN hSP
    simpa only [← compl_eq_univ_sdiff, fpa, ch7, eWp] using
      (yut I i.1 i.2).2
  choose V W hV hW aNL exO hPV hNW hVW hcover ctW cvq using hex
  have fYc (i : cKr I) :
      ch7 E i.1 I.parent ⊆ ch8 I := by
    intro x hx
    exact mbq I i.1 i.2 hx
  have p2d (i : cKr I) :
      cCM E i.1 I.parent (-((E).vP i.1).b9.epsilon⁻¹) 0 ⊆
        ch8 I := by
    intro x hx
    exact yuu I i.1 i.2 hx
  have yuv (i : cKr I) :
      Disjoint (cCM E i.1 I.parent 0 ((E).vP i.1).b9.epsilon⁻¹)
        (ch8 I) := by
    apply Set.disjoint_left.mpr
    intro x hxP hxA
    exact Set.disjoint_left.mp (yuw I i.1) hxP hxA
  have hroot (i : cKr I) : Disjoint (V i) (ch8 I) := by
    obtain ⟨_, hSne, hU, hSU, hsplit, _, _, _, _⟩ :=
      jZl E i.1 I.parent
        (gKK I i.1 i.2)
    have kO : Disjoint (ch8 I ∩ V i) (eyt E i.1 I.parent) := by
      apply Set.disjoint_left.mpr
      rintro x ⟨hxA, hxV⟩ hxU
      have hxS : x ∉ ch7 E i.1 I.parent :=
        (hcover i).subset (Or.inl hxV)
      rcases hsplit.subset ⟨hxU, hxS⟩ with hxN | hxP
      · exact Set.disjoint_left.mp (hVW i) hxV (hNW i hxN)
      · exact Set.disjoint_left.mp (yuv i) hxP hxA
    have hout : (ch8 I \ V i).Nonempty := by
      obtain ⟨x, hxS⟩ := hSne
      exact ⟨x, fYc i hxS, fun hxV => (hcover i).subset (Or.inl hxV) hxS⟩
    have cW : frontier (V i) ⊆ eyt E i.1 I.parent := by
      rw [ctW i]
      exact hSU
    exact ((p2e I).isPreconnected.yux
      (jZm I) (hV i) hU cW kO hout).symm
  have p2f (i : cKr I) : frontier (V i) ⊆ ch8 I := by
    rw [ctW i]
    exact fYc i
  have edD (i : cKr I) : (frontier (V i)).Nonempty := by
    rw [ctW i]
    exact gKK I i.1 i.2
  have yuy : Pairwise (fun i j => Disjoint (frontier (V i)) (frontier (V j))) := by
    intro i j hij
    rw [ctW i, ctW j]
    exact yuz I i.1 j.1 (fun h => hij (Subtype.ext h))
  have hdisjoint : Pairwise (fun i j => Disjoint (V i) (V j)) :=
    yuA V hV (fun i => (aNL i).isPreconnected)
      hroot p2f edD yuy
  have p2g : frontier (ch8 I) =
      ⋃ i : cKr I, ch7 E i.1 I.parent := by
    simpa only [iUnion_subtype, ch7, eWp, fpa] using
      yuB I
  have kL (i : cKr I) :
      eyt E i.1 I.parent ⊆ ch8 I ∪ V i := by
    obtain ⟨_, _, _, _, hsplit, _, _, _, _⟩ :=
      jZl E i.1 I.parent
        (gKK I i.1 i.2)
    intro x hxU
    by_cases hxS : x ∈ ch7 E i.1 I.parent
    · exact Or.inl (fYc i hxS)
    · rcases hsplit.subset ⟨hxU, hxS⟩ with hxN | hxP
      · exact Or.inl (p2d i hxN)
      · exact Or.inr (hPV i hxP)
  have ajC : ch8 I ∪ ⋃ i, V i = univ := by
    apply yuC (jZm I)
      (p2e I).nonempty V hV p2f
    intro x hx
    rw [p2g] at hx
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
    obtain ⟨_, _, hU, hSU, _, _, _, _, _⟩ :=
      jZl E i.1 I.parent
        (gKK I i.1 i.2)
    exact ⟨i, Filter.mem_of_superset (hU.mem_nhds (hSU hxi)) (kL i)⟩
  exact ⟨{
    caps := cKr I
    root := ch8 I
    p15 := jZm I
    c2l := mbr I
    outward := V
    p2a := hV
    iBX := hroot
    mbo := hdisjoint
    cover := ajC
    mbm := p2g
    jZk := p2d
    mbn := hPV
    iBY := fun i => p2h I i.1 i.2
  }⟩
end PoincareMT.au6
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.au6.Transport
variable {g₀ : k5} {D : ayb.{u} g₀}
  {T : ℝ} {hT : T ∈ D.flow.lG}
  [Nonempty (D.flow.slice T).carrier]
  {I : d7N D T hT}
theorem yvt
    (Q : fo6 I.todVw) :
    ∀ eta : ℝ, 0 < eta → ∃ d : ℝ, 0 < d ∧
      ∀ t : ℝ, T - d < t → t < T →
        ∃ f : C(I.parent.carrier.carrier, I.child.carrier.carrier),
          ContMDiff (𝓡 3) (𝓡 3) ∞ f ∧
          f I.parent.basepoint = Q.da0 ∧
          ContinuousMap.Homotopic f Q.map ∧
          ∀ x y, I.bSW.edist (f x) (f y) ≤
            ENNReal.ofReal (1 + eta) * (I.cAu t).edist x y := by
  let : CompactSpace I.parent.carrier.carrier := isCompact_univ_iff.mp I.parent.compact
  let : CompactSpace I.child.carrier.carrier := isCompact_univ_iff.mp I.child.compact
  let : SimplyConnectedSpace I.parent.carrier.carrier := I.gxa
  let : SimplyConnectedSpace I.child.carrier.carrier := I.fNj
  intro eta jh
  let theta : ℝ := min 1 (eta / 8)
  have lX : 0 < theta := lt_min zero_lt_one (by positivity)
  have a4a : theta ≤ 1 := min_le_left _ _
  have afnv : theta ≤ eta / 8 := min_le_right _ _
  have aed : (1 + theta) * (1 + theta + theta) ≤ 1 + eta := by
    nlinarith [mul_le_of_le_one_right lX.le a4a]
  obtain ⟨d, hd, _, aIB⟩ := Q.p1P theta lX
  refine ⟨d, hd, fun t ht htT => ?_⟩
  obtain ⟨r, hr, mbB⟩ := yvu
    (I.cAu t) I.bSW Q.da0 lX
  obtain ⟨f, hf, hhom, lZ, hbound⟩ := yvk
    (I.cAu t) I.bSW Q.map (L := 1 + theta)
    (epsilon := r) (sigma := theta) (by linarith) hr lX (aIB t ht htT)
  have yvv : I.bSW.edist (f I.parent.basepoint) Q.da0 <
      ENNReal.ofReal r := by
    rw [← Q.based]
    exact lZ I.parent.basepoint
  obtain ⟨f', hf', hbase, mbC, aWT⟩ :=
    mbB f hf I.parent.basepoint yvv (1 + theta + theta) hbound
  refine ⟨f', hf', hbase, mbC.trans hhom, fun x y => (aWT x y).trans ?_⟩
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal aed) le_rfl
end PoincareMT.au6.Transport
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.au6.Transport
theorem ywV
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (h : ContinuousMap.Homotopic f g) :
    dri f = dri g := by
  let H : TopCat.Homotopy (TopCat.ofHom f) (TopCat.ofHom g) := Classical.choice h
  exact congrArg (fun k => k.hom)
    (H.congr_homologyMap_singularChainComplexFunctor
      (ModuleCat.of ℤ (ULift.{u} ℤ)) 3)
variable {g₀ : k5} {D : ayb.{u} g₀}
  {T : ℝ} {hT : T ∈ D.flow.lG}
  [Nonempty (D.flow.slice T).carrier]
  {I : d7N D T hT}
  (Q : fo6 I.todVw)
theorem p2L :
    Function.Bijective (dri Q.map) := by
  let : CompactSpace I.parent.carrier.carrier :=
    isCompact_univ_iff.mp I.parent.compact
  let : CompactSpace I.child.carrier.carrier :=
    isCompact_univ_iff.mp I.child.compact
  let : SimplyConnectedSpace I.parent.carrier.carrier := I.gxa
  let : SimplyConnectedSpace I.child.carrier.carrier := I.fNj
  obtain ⟨x, hx, huniq⟩ := ywR Q
  exact PoincareMT.au6.Topology.yvb
    Q.map x (ywS Q) hx (fun _ _ => rfl) huniq
noncomputable def mbS :
    dq6 I.parent.carrier.carrier ≃ₗ[ℤ]
      dq6 I.child.carrier.carrier :=
  LinearEquiv.ofBijective (dri Q.map)
    (p2L Q)
noncomputable def mbQ :
    dq6 I.child.carrier.carrier ≃ₗ[ℤ] ULift.{u} ℤ :=
  (mbS Q).symm.trans I.fZw
theorem p2J (z : dq6 I.parent.carrier.carrier) :
    mbQ Q (dri Q.map z) =
      I.fZw z := by
  change I.fZw
    ((mbS Q).symm (mbS Q z)) = _
  rw [LinearEquiv.symm_apply_apply]
theorem ywM
    {f : C(I.parent.carrier.carrier, I.child.carrier.carrier)}
    (hf : ContinuousMap.Homotopic f Q.map)
    (z : dq6 I.parent.carrier.carrier) :
    mbQ Q (dri f z) =
      I.fZw z := by
  rw [ywV hf]
  exact p2J Q z
end PoincareMT.au6.Transport
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
open Poincare.Analysis.Calculus
theorem RiemannianMetric.fUP
    {n : ℕ} {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y] [IsManifold (𝓡 n) ∞ Y]
    (g : RiemannianMetric n Y) {p q : EuclideanSpace ℝ (Fin n) → Y}
    {x : EuclideanSpace ℝ (Fin n)} (h : p =ᶠ[𝓝 x] q) :
    g.c7 p x = g.c7 q x := by
  ext v w
  change g.inner (p x) (mfderiv (𝓡 n) (𝓡 n) p x v) (mfderiv (𝓡 n) (𝓡 n) p x w) =
    g.inner (q x) (mfderiv (𝓡 n) (𝓡 n) q x v) (mfderiv (𝓡 n) (𝓡 n) q x w)
  rw [h.mfderiv_eq, h.self_of_nhds]
theorem RiemannianMetric.ygF
    {n : ℕ} {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y] [IsManifold (𝓡 n) ∞ Y]
    (g : RiemannianMetric n Y) {p q : EuclideanSpace ℝ (Fin n) → Y}
    {x : EuclideanSpace ℝ (Fin n)} (h : p =ᶠ[𝓝 x] q) :
    g.c7 p =ᶠ[𝓝 x] g.c7 q := by
  filter_upwards [h.eventually_nhds] with y hy
  exact g.fUP hy
namespace arM
variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [T3Space M] [SecondCountableTopology M]
  {G : uO.{u}} {T : ℝ} {H : zX G T M}
  (Q : arM H) [Nonempty (Q.extension.extended.slice T).carrier]
theorem ygG
    {V : Set (EuclideanSpace ℝ (Fin 3))} (hV : IsOpen V)
    {p : EuclideanSpace ℝ (Fin 3) → M}
    (hp : ContMDiffOn (𝓡 3) (𝓡 3) ∞ p V)
    (hmap : MapsTo p V H.reference.anV)
    (k : ℕ) (K : Set (EuclideanSpace ℝ (Fin 3))) (hK : IsCompact K) (hKV : K ⊆ V) :
    TendstoUniformlyOn
      (fun t => iteratedFDeriv ℝ k ((H.reference.flow.metric t).c7 p))
      (iteratedFDeriv ℝ k
        (Q.eVA.c7 (Q.dFH ∘ p))) (𝓝[<] T) K := by
  have hf := Q.l8P.comp hp hmap
  have hc := Q.l2E.ygH
    Q.iyp hV hf k K hK hKV
  apply hc.congr
  refine Eventually.of_forall fun t x hx => ?_
  have heq : Q.bek ∘ (Q.dFH ∘ p) =ᶠ[𝓝 x] p := by
    filter_upwards [hV.mem_nhds (hKV hx)] with y hy
    exact Q.l8Q (hmap hy)
  exact (((H.reference.flow.metric t).ygF heq).iteratedFDeriv
    ℝ k).self_of_nhds
theorem ygI
    {V : Set (EuclideanSpace ℝ (Fin 3))} (hV : IsOpen V)
    {p : EuclideanSpace ℝ (Fin 3) → M}
    (hp : ContMDiffOn (𝓡 3) (𝓡 3) ∞ p V)
    (hmap : MapsTo p V H.reference.anV)
    (k : ℕ) (a b : Fin 3) (K : Set (EuclideanSpace ℝ (Fin 3)))
    (hK : IsCompact K) (hKV : K ⊆ V) :
    TendstoUniformlyOn
      (fun t => iteratedFDeriv ℝ k (bd6 (H.reference.flow.metric t) p a b))
      (iteratedFDeriv ℝ k
        (bd6 Q.eVA (Q.dFH ∘ p) a b)) (𝓝[<] T) K := by
  let E := EuclideanSpace ℝ (Fin 3)
  let B := E →L[ℝ] E →L[ℝ] ℝ
  let ev := pX8 (E := E) (B := B) (F := ℝ) k (dVn a b)
  have hc := ev.uniformContinuous.comp_tendstoUniformlyOn
    (Q.ygG hV hp hmap k K hK hKV)
  have hf := Q.l8P.comp hp hmap
  apply (hc.congr (Eventually.of_forall fun t x hx => ?_)).congr_right
  · intro x hx
    exact ((dVn a b).iteratedFDeriv_comp_left
      (Q.eVA.aii
        ((hf x (hKV hx)).contMDiffAt (hV.mem_nhds (hKV hx))))
      (by exact_mod_cast le_top)).symm
  · exact ((dVn a b).iteratedFDeriv_comp_left
      ((H.reference.flow.metric t).aii
        ((hp x (hKV hx)).contMDiffAt (hV.mem_nhds (hKV hx))))
      (by exact_mod_cast le_top)).symm
end arM
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Topology ENNReal
universe u
namespace PoincareMT.aGo
variable {F : kW.{u}} {T : ℝ} (I : aGo F T)
include I
theorem pXb :
    ∃ L : ℝ≥0∞, L ≠ ⊤ ∧
      Tendsto (fun t => m7 (F.metric t) univ) (𝓝[<] T) (𝓝 L) := by
  apply ENNReal.pXc (k := 6) I.akS.start_lt
    (ahq.l8f F I.akS.ea6).ne
  intro s hs t ht hst
  have hJ : Icc s t ⊆ F.vO := fun r hr =>
    I.akS.afN ⟨hs.1.trans hr.1, hr.2.trans_lt ht.2⟩
  have hfree : Disjoint F.lG (Ioc s t) := by
    apply I.akS.dD8.mono_right
    intro r hr
    exact ⟨hs.1.trans_lt hr.1, hr.2.trans_lt ht.2⟩
  exact ahq.l8g F hst hJ hfree
    (fun r hr => I.amQ r (hJ hr))
end PoincareMT.aGo
end
section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.bPT
variable (F : kW.{u}) {a : ℝ} (ha : a ∈ F.vO)
    [IsEmpty (F.slice a).carrier]
noncomputable def identify (t : ℝ) (ht : t ∈ F.vO) :
    Diffeomorph (𝓡 3) (𝓡 3) (F.slice t).carrier (slice F a t).carrier ∞ := by
  classical
  by_cases hta : t ≤ a
  · exact aIO.identify F.slice (fun s => min s a) t (min_eq_left hta)
  · letI := F.bMs a t ha ht (lt_of_not_ge hta).le inferInstance
    letI := jNa F a (lt_of_not_ge hta).le
    exact Diffeomorph.empty
theorem fUb (t : ℝ) (ht : t ∈ F.vO) (hta : t ≤ a) :
    identify F ha t ht =
      aIO.identify F.slice (fun s => min s a) t (min_eq_left hta) := by
  unfold identify
  exact dif_pos hta
theorem ipK (t : ℝ) (ht : t ∈ F.vO) (x : (F.slice t).carrier) :
    HEq (identify F ha t ht x) x := by
  classical
  by_cases hta : t ≤ a
  · simpa only [identify, dif_pos hta, slice] using
      aIO.fT9 F.slice (fun s => min s a) t (min_eq_left hta) x
  · let := F.bMs a t ha ht (lt_of_not_ge hta).le inferInstance
    exact isEmptyElim x
theorem lJT (t : ℝ) (ht : t ∈ F.vO)
    (x : (F.slice t).carrier) (v w : TangentSpace (𝓡 3) x) :
    (metric F a t).inner (identify F ha t ht x)
      (mfderiv (𝓡 3) (𝓡 3) (identify F ha t ht) x v)
      (mfderiv (𝓡 3) (𝓡 3) (identify F ha t ht) x w) =
        (F.metric t).inner x v w := by
  classical
  by_cases hta : t ≤ a
  · rw [fUb F ha t ht hta]
    exact aIO.lJT F.slice F.metric
      (fun s => min s a) t (min_eq_left hta) x v w
  · let := F.bMs a t ha ht (lt_of_not_ge hta).le inferInstance
    exact isEmptyElim x
theorem wB8 (p q : ℝ) (hpq : p < q)
    (hJ : Icc p q ⊆ F.vO) (hfree : Disjoint F.lG (Ioc p q))
    (hJ' : Icc p q ⊆ Ici 0) (s t : Icc p q) (x : (F.slice s.1).carrier) :
    (bAT F ha p q hpq hJ' hfree).transport s t (identify F ha s.1 (hJ s.2) x) =
      identify F ha t.1 (hJ t.2)
        ((F.am3 p q hpq hJ hfree).transport s t x) := by
  have hqa := ipJ F ha p q hpq hJ' hfree s.2
    (identify F ha s.1 (hJ s.2) x)
  have hleft := ipI F ha p q hpq hJ' hfree hqa hJ s t
    (ipK F ha s.1 (hJ s.2) x)
  exact eq_of_heq (hleft.trans (ipK F ha t.1 (hJ t.2) _).symm)
end PoincareMT.bPT
end
section
set_option backward.isDefEq.respectTransparency true
open Set
universe u
namespace PoincareMT
theorem apF.iBI
    {S : afB.{u}} {p : afC S.constants}
    {F : kW.{u}} {O : adG F}
    (old : apF p F O) (hp : S.avL p)
    (t : ℝ) (ht : 0 ≤ t) : F.parameters.delta t ≤ S.bd7 := by
  have hzero : (0 : ℝ) ∈ auk 0 := by
    change (0 : ℝ) ≤ 0 ∧ 0 < (2 : ℝ) ^ 0 / 32
    norm_num
  have hbound := old.eaY 0 (Nat.zero_le _) 0
    ⟨⟨le_rfl, O.bMv⟩, hzero⟩
  exact (F.parameters.fT2 (by simpa only [Set.mem_Ici] using (le_refl (0 : ℝ)))
    (by simpa only [Set.mem_Ici] using ht) ht).trans (hbound.trans_eq hp.gJD)
namespace bfZ
variable {S : afB.{u}} (A : bfZ S)
noncomputable def cCJ (r : ℝ) : ℝ :=
  min r (A.component.bo6 + 1)⁻¹
theorem gKy {r : ℝ} (hr : 0 < r) : 0 < A.cCJ r := by
  apply lt_min hr
  apply inv_pos.mpr
  linarith [A.component.fWU]
theorem jZb (r : ℝ) : A.cCJ r ≤ r := min_le_left _ _
theorem p1y {r Q : ℝ} (hr : 0 < r) (hre : r ≤ S.setup.epsilon)
    (hQ : (A.cCJ r)⁻¹ ^ 2 ≤ Q) :
    A.component.bo6 ≤ Q ∧ (40000 : ℝ) ≤ Q := by
  have hr0 := A.gKy hr
  have cQ : A.cCJ r ≤ (1 : ℝ) / 200 :=
    (A.jZb r).trans (hre.trans (S.setup.a3g.trans (min_le_left _ _)))
  have hi := one_div_le_one_div_of_le hr0 cQ
  norm_num [one_div] at hi
  have abo := one_div_le_one_div_of_le hr0
    (show A.cCJ r ≤ (A.component.bo6 + 1)⁻¹ from min_le_right _ _)
  simp only [one_div, inv_inv] at abo
  have hs : (A.component.bo6 + 1) ^ 2 ≤ (A.cCJ r)⁻¹ ^ 2 := by
    gcongr
    linarith [A.component.fWU]
  constructor
  · nlinarith [A.component.fWU]
  · nlinarith
theorem ysY {F : kW.{u}} (O : adG F)
    {r t : ℝ} (hr : 0 < r) (hre : r ≤ S.setup.epsilon)
    (ht : t ∈ abg O) (x : (F.slice t).carrier)
    (hQ : (A.cCJ r)⁻¹ ^ 2 ≤ (F.connection t).aF x) :
    Icc (t - A.component.duration / (F.connection t).aF x) t ⊆
      abg O := by
  have abo := (A.p1y hr hre hQ).2
  have pTt : (1 : ℝ) / 16 < t := by
    by_contra h
    have hbound := ((S.aiz.gEy F).2 t
      (O.adn ht) (le_of_not_gt h) x).2.1
    nlinarith [le_abs_self ((F.connection t).aF x)]
  have a1V : A.component.duration / (F.connection t).aF x ≤
      (1 : ℝ) / 40000 := by
    calc
      _ ≤ 1 / (F.connection t).aF x :=
        div_le_div_of_nonneg_right A.component.lVL (by linarith)
      _ ≤ 1 / 40000 := one_div_le_one_div_of_le (by norm_num) abo
  intro s hs
  exact ⟨by linarith [hs.1], hs.2.trans_lt ht.2⟩
theorem ysZ
    {p : afC S.constants} {F : kW.{u}}
    {O : adG F} (old : apF p F O)
    (hp : S.avL p) {r : ℝ} (hr : 0 < r) (hre : r ≤ S.setup.epsilon)
    (t : ℝ) (ht : 0 ≤ t) : F.parameters.delta t * r < A.cCJ r := by
  have hdelta := old.iBI hp t ht
  have maY := F.parameters.avI t ht
  have hepsilon : S.setup.epsilon ≤ (1 : ℝ) / 200 :=
    S.setup.a3g.trans (min_le_left _ _)
  have hD : S.bd7 ≤ S.aiz.beta * S.setup.epsilon / 3 :=
    S.aiz.pmR_eq.le.trans (min_le_left _ _)
  have hD1 : S.bd7 < 1 := by
    have hprod := mul_lt_mul_of_pos_right S.aiz.c2q S.setup.epsilon_pos
    nlinarith
  have jD : F.parameters.delta t * r ≤ S.bd7 * S.setup.epsilon :=
    (mul_le_mul_of_nonneg_left hre maY.le).trans
      (mul_le_mul_of_nonneg_right hdelta S.setup.epsilon_pos.le)
  have ha : 0 < (A.component.bo6 + 1)⁻¹ := by
    apply inv_pos.mpr
    linarith [A.component.fWU]
  apply lt_min
  · simpa only [one_mul] using mul_lt_mul_of_pos_right (hdelta.trans_lt hD1) hr
  · nlinarith [A.iA1]
end bfZ
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
universe u
namespace PoincareMT
theorem afB.avL.bJk
    {S : afB.{u}}
    {p : afC S.constants} (hp : S.avL p)
    (Q : cbO.{u} p) (R : bMu p Q) :
    S.avL (p.bJk Q R) := by
  exact {
    ayk := (afC.yti p Q R).trans hp.ayk
    wBz_eq := (afC.ytj p Q R).trans
      hp.wBz_eq
    gJD := (afC.ytk p Q R).trans
      hp.gJD
  }
private theorem gKw : Monotone wO := by
  intro i j hij
  exact div_le_div_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hij) (by norm_num)
private theorem ytl {K : agd}
    (p : afC K) : auk p.i ⊆ aOG p := by
  intro t ht
  have hi : p.i ≠ 0 := Nat.ne_of_gt p.i_pos
  simp only [auk, hi, if_false, Set.mem_Ico] at ht
  exact ⟨ht.1, ht.2.trans_le (gKw (Nat.le_succ _))⟩
private theorem ytm {K : agd}
    (p : afC K) : bJm p.i ⊆ aOG p := by
  intro t ht
  exact ⟨(gKw (Nat.sub_le p.i 1)).trans ht.1, ht.2⟩
private theorem p1D
    (n : ℕ) {t : ℝ} (ht0 : 0 ≤ t)
    (htn : t < wO n) :
    ∃ j : Fin (n + 1), t ∈ auk j.val := by
  induction n with
  | zero =>
      refine ⟨0, ?_⟩
      simpa [auk] using And.intro ht0 htn
  | succ n ih =>
      by_cases aeH : t < wO n
      · obtain ⟨j, hj⟩ := ih aeH
        exact ⟨j.castSucc, hj⟩
      · refine ⟨Fin.last (n + 1), ?_⟩
        have ffO : wO n ≤ t := le_of_not_gt aeH
        simpa [auk, Nat.succ_ne_zero] using And.intro ffO htn
theorem apF.bJk
    {K : agd} {p : afC K}
    {Q : cbO.{u} p} {R : bMu p Q}
    {F : kW.{u}} {O : adG F}
    (old : apF p F O)
    (canonical : apl F (abg O) R.nO)
    (asd : cBJ F (abg O) Q.bv7)
    (eTs : ∀ t ∈ bJm p.i, F.parameters.r t = R.nO)
    (gEv : ∀ t ∈ bJm p.i,
      F.parameters.kappa t = Q.bv7)
    (fUm : ∀ t ∈ bJm p.i,
      F.parameters.h t = p.setup.selector.h
        (F.parameters.delta t * F.parameters.r t) (F.parameters.delta t))
    (gEw : ∀ t ∈ aOG p, F.parameters.delta t ≤ R.bo1) :
    apF (p.bJk Q R) F O := by
  refine {
    alW := old.alW
    aZ0 := old.aZ0
    aaX := old.aaX
    C_eq := old.C_eq
    admissible := old.admissible
    amQ := old.amQ
    canonical := ?_
    asd := ?_
    eaY := ?_
    dD5 := ?_
    dD6 := ?_
    eaZ := ?_
  }
  · change ∀ j : Fin ((p.i + 1) + 1), j.val ≤ p.i + 1 →
      apl F (abg O ∩ auk j.val)
        ((p.bJk Q R).r j)
    intro j _hj
    cases j using Fin.lastCases with
    | last =>
        simp only [afC.lJH]
        intro t ht htF x hx
        exact canonical t ht.1 htF x hx
    | cast j =>
        simpa only [Fin.val_castSucc, afC.lJM]
          using old.canonical j (Nat.le_of_lt_succ j.isLt)
  · change ∀ j : Fin ((p.i + 1) + 1), j.val ≤ p.i + 1 →
      cBJ F (abg O ∩ auk j.val)
        ((p.bJk Q R).kappa j)
    intro j _hj
    cases j using Fin.lastCases with
    | last =>
        simp only [afC.lJI]
        intro t ht htF
        exact asd t ht.1 htF
    | cast j =>
        simpa only [Fin.val_castSucc, afC.lJN]
          using old.asd j (Nat.le_of_lt_succ j.isLt)
  · change ∀ j : Fin ((p.i + 1) + 1), j.val ≤ p.i + 1 →
      ∀ t ∈ abg O ∩ auk j.val,
        F.parameters.delta t ≤ (p.bJk Q R).Delta j
    intro j _hj
    cases j using Fin.lastCases with
    | last =>
        intro t ht
        have f0q : t ∈ bJm p.i := by
          simpa [auk, bJm] using ht.2
        simpa only [afC.ytn] using
          gEw t (ytm p f0q)
    | cast j =>
        intro t ht
        by_cases hj : j = Fin.last p.i
        · subst j
          simpa only [afC.pmT] using
            gEw t (ytl p ht.2)
        · have hjlt : j.val < p.i := by
            have ieK := Nat.le_of_lt_succ j.isLt
            have cF6 : j.val ≠ p.i := fun heq => hj (Fin.ext heq)
            omega
          rw [afC.pmV p Q R j hjlt]
          exact old.eaY j (Nat.le_of_lt_succ j.isLt) t ht
  · change ∀ j : Fin ((p.i + 1) + 1), j.val ≤ p.i + 1 →
      ∀ t ∈ abg O ∩ auk j.val,
        F.parameters.r t = (p.bJk Q R).r j
    intro j _hj
    cases j using Fin.lastCases with
    | last =>
        intro t ht
        have f0q : t ∈ bJm p.i := by
          simpa [auk, bJm] using ht.2
        simpa only [afC.lJH] using eTs t f0q
    | cast j =>
        simpa only [Fin.val_castSucc, afC.lJM]
          using old.dD5 j (Nat.le_of_lt_succ j.isLt)
  · change ∀ j : Fin ((p.i + 1) + 1), j.val ≤ p.i + 1 →
      ∀ t ∈ abg O ∩ auk j.val,
        F.parameters.kappa t = (p.bJk Q R).kappa j
    intro j _hj
    cases j using Fin.lastCases with
    | last =>
        intro t ht
        have f0q : t ∈ bJm p.i := by
          simpa [auk, bJm] using ht.2
        simpa only [afC.lJI] using
          gEv t f0q
    | cast j =>
        simpa only [Fin.val_castSucc, afC.lJN]
          using old.dD6 j (Nat.le_of_lt_succ j.isLt)
  · intro j _hj
    cases j using Fin.lastCases with
    | last =>
        intro t ht
        have f0q : t ∈ bJm p.i := by
          simpa [auk, bJm] using ht.2
        exact fUm t f0q
    | cast j =>
        exact old.eaZ j (Nat.le_of_lt_succ j.isLt)
theorem apF.wDS
    {K : agd} {p : afC K}
    {Q : cbO.{u} p}
    {F : kW.{u}} {O : adG F}
    (old : apF p F O)
    (hnext : bMw p O)
    (asd : cBJ F (abg O)
      Q.bv7)
    (gEv : ∀ t ∈ bJm p.i,
      F.parameters.kappa t = Q.bv7) :
    lJ9 F (abg O) := by
  intro t ht htF x hx r hr hre e hzero kq
  by_cases hnew : t ∈ bJm p.i
  · have hv := asd t ht htF x hx r hr hre e hzero kq
    simpa [gEv t hnew] using hv
  · have ht0 : 0 ≤ t := ht.1
    have htH : t < O.H := ht.2
    have hti : t < wO p.i := by
      by_contra hnot
      have hti' : wO p.i ≤ t := le_of_not_gt hnot
      have feP : t < wO (p.i + 1) :=
        lt_of_lt_of_le htH hnext.2
      exact hnew ⟨hti', feP⟩
    obtain ⟨j, hj⟩ := p1D p.i ht0 hti
    have djN : j.val ≤ p.i := Nat.le_of_lt_succ j.isLt
    have iBJ : t ∈ abg O ∩ auk j.val :=
      ⟨ht, hj⟩
    have hv := old.asd j djN t iBJ htF x hx r hr hre e hzero kq
    have hk := old.dD6 j djN t iBJ
    simpa [hk] using hv
theorem apF.ys7
    {K : agd} {p : afC K}
    {Q : cbO.{u} p} {R : bMu p Q}
    {F : kW.{u}} {O : adG F}
    (old : apF p F O)
    (evY : O.H ≤ wO (p.i + 1))
    (canonical : apl F (abg O) R.nO)
    (eTs : ∀ t ∈ bJm p.i, F.parameters.r t = R.nO) :
    ∀ t ∈ abg O, ∀ _htF : t ∈ F.vO,
      ∀ x : (F.slice t).carrier,
        (F.parameters.r t)⁻¹ ^ 2 ≤ (F.connection t).aF x →
          ajR F t x F.parameters.epsilon F.parameters.C := by
  intro t ht htF x hx
  by_cases hnew : t ∈ bJm p.i
  · exact canonical t ht htF x (by simpa only [eTs t hnew] using hx)
  · have hti : t < wO p.i := by
      by_contra hnot
      exact hnew ⟨le_of_not_gt hnot, ht.2.trans_le evY⟩
    obtain ⟨j, hj⟩ := p1D p.i ht.1 hti
    have djN : j.val ≤ p.i := Nat.le_of_lt_succ j.isLt
    have iBJ : t ∈ abg O ∩ auk j.val := ⟨ht, hj⟩
    exact old.canonical j djN t iBJ htF x
      (by simpa only [old.dD5 j djN t iBJ] using hx)
end PoincareMT
end
section
set_option maxSynthPendingDepth 12
open scoped ContDiff Topology BigOperators
namespace PoincareMT.adY
theorem lVd (g₀ : k5)
    {x : cZ} (hx : x ∈ tsupport (cb0 g₀)) :
    x ≠ 0 ∧ aGN g₀ x < 2 := by
  have hrad := pDn g₀ hx
  have ju : aGN g₀ x ≤ 7 / 4 := by
    change g₀.s9.radius + 4 - 7 / 4 ≤ acJ g₀ ‖x‖ at hrad
    unfold aGN
    linarith only [hrad]
  refine ⟨?_, by linarith only [ju]⟩
  intro hz
  rw [hz, fWG] at ju
  linarith [g₀.s9.radius_pos]
set_option maxHeartbeats 800000 in
theorem xki
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g₀ : k5) (C q : ℝ) {r : ℝ} (hr : 0 < r)
    {K : Set cZ} (hK : IsCompact K) (m : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ epsilon : ℝ, epsilon ∈ Set.Icc (0 : ℝ) 1 →
      ∀ B : cZ → F,
      (∀ x ∈ K ∩ tsupport (cb0 g₀), ContDiffAt ℝ ∞ B x) →
      ∀ b : ℝ, 0 ≤ b →
      (∀ k : ℕ, k ≤ m → ∀ x ∈ K ∩ tsupport (cb0 g₀),
        ‖iteratedFDeriv ℝ k B x‖ ≤ b) →
      ∀ k : ℕ, k ≤ m → ∀ x ∈ K,
        ‖iteratedFDeriv ℝ k (fun y =>
          (bcH g₀ C q epsilon r y * cb0 g₀ y) • B y) x‖ ≤
            A * b := by
  let f : ℝ → cZ → ℝ := fun e y =>
    bcH g₀ C q e r y * cb0 g₀ y
  have hf : ContDiff ℝ ∞ (Function.uncurry f) :=
    (pEb g₀ C q hr).mul
      ((lUX g₀).comp contDiff_snd)
  obtain ⟨A, hA, hbound⟩ := xk6 hf
    (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)) hK m
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  refine ⟨2 ^ m * A,
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hA, ?_⟩
  intro epsilon hepsilon B hB b hb a34 k hk x hx
  by_cases hsupport : x ∈ tsupport (cb0 g₀)
  · have hfe : ContDiff ℝ ∞ (f epsilon) :=
      hf.comp (f := fun y : cZ => (epsilon, y))
        (contDiff_const.prodMk contDiff_id)
    calc
      _ ≤ ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) *
          ‖iteratedFDeriv ℝ j (f epsilon) x‖ * ‖iteratedFDeriv ℝ (k - j) B x‖ :=
        Poincare.Analysis.Calculus.dDl
          hfe.contDiffAt (hB x ⟨hx, hsupport⟩) k
      _ ≤ ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * A * b := by
        apply Finset.sum_le_sum
        intro j hj
        have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (hbound epsilon hepsilon j (hjk.trans hk) x hx)
            (Nat.cast_nonneg _))
          (a34 (k - j) ((Nat.sub_le _ _).trans hk) x ⟨hx, hsupport⟩)
          (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hA0)
      _ = 2 ^ k * A * b := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        have hsum : (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ)) = (2 : ℝ) ^ k := by
          exact_mod_cast Nat.sum_range_choose k
        rw [hsum]
      _ ≤ (2 ^ m * A) * b := by gcongr <;> norm_num
  · have heq : (fun y => f epsilon y • B y) =ᶠ[nhds x] fun _ => (0 : F) := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hsupport] with y hy
      simp only [Pi.zero_apply] at hy
      simp [f, hy]
    change ‖iteratedFDeriv ℝ k (fun y => f epsilon y • B y) x‖ ≤ _
    rw [(heq.iteratedFDeriv ℝ k).self_of_nhds]
    simp only [iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
    positivity
end PoincareMT.adY
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Topology RealInnerProductSpace
namespace PoincareMT.adY
theorem xjr (g₀ : k5)
    (theta : aZ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => g₀.s9.coordinate (theta, s))
      ((aEe g₀ ‖g₀.s9.coordinate (theta, t)‖)⁻¹ •
        (‖g₀.s9.coordinate (theta, t)‖⁻¹ •
          g₀.s9.coordinate (theta, t))) t := by
  let gamma : ℝ → cZ := fun s => g₀.s9.coordinate (theta, s)
  have hx : gamma t ≠ 0 := ewS g₀ (theta, t) ht.le
  have hd : DifferentiableAt ℝ gamma t :=
    (jSF g₀ theta ht.le).contDiffAt.differentiableAt (by simp)
  have oM := pDA g₀ theta ht.le
  have hv : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) gamma t 1 = deriv gamma t := by
    rw [mfderiv_eq_fderiv]
    rfl
  change Real.sqrt (g₀.metric.inner (gamma t)
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) gamma t 1)
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) gamma t 1)) = 1 at oM
  rw [hv] at oM
  have d7 : g₀.metric.inner (gamma t) (deriv gamma t) (deriv gamma t) = 1 :=
    Real.sqrt_eq_one.mp oM
  have heq : (fun s => acJ g₀ ‖gamma s‖) =ᶠ[nhds t]
      (fun s => g₀.s9.radius + s) := by
    filter_upwards [eventually_gt_nhds ht] with s hs
    exact pDB g₀ (theta, s) hs.le
  have aj7 : HasDerivAt (fun s : ℝ => g₀.s9.radius + s) 1 t := by
    convert! (hasDerivAt_id t).const_add g₀.s9.radius using 1
  have ads := (fUL g₀ hd.hasDerivAt hx).unique
    (aj7.congr_of_eventuallyEq heq)
  exact hd.hasDerivAt.congr_deriv (lLK g₀ hx d7 ads)
theorem pDC (g₀ : k5)
    (theta : aZ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => ‖g₀.s9.coordinate (theta, s)‖⁻¹ •
      g₀.s9.coordinate (theta, s)) 0 t := by
  let gamma : ℝ → cZ := fun s => g₀.s9.coordinate (theta, s)
  let q := ‖gamma t‖
  let a := (aEe g₀ q)⁻¹
  let u := q⁻¹ • gamma t
  have hx : gamma t ≠ 0 := ewS g₀ (theta, t) ht.le
  have hq : q ≠ 0 := norm_ne_zero_iff.mpr hx
  have hu : ‖u‖ = 1 := by simp [u, q, norm_smul, norm_ne_zero_iff.mpr hx]
  have huu : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hg : HasDerivAt gamma (a • u) t := xjr g₀ theta ht
  have hnorm : HasDerivAt (fun s => ‖gamma s‖) a t := by
    have h := pDz hg hx
    change HasDerivAt (fun s => ‖gamma s‖) (inner ℝ u (a • u)) t at h
    simpa only [real_inner_smul_right, huu, mul_one] using h
  apply ((hnorm.inv hq).smul hg).congr_deriv
  change q⁻¹ • (a • (q⁻¹ • gamma t)) + (-a / q ^ 2) • gamma t = 0
  have hc : q⁻¹ * (a * q⁻¹) + (-a / q ^ 2) = 0 := by
    field_simp
    ring
  simp only [smul_smul, ← add_smul, hc, zero_smul]
theorem xjs (g₀ : k5)
    (theta : aZ) {t : ℝ} (ht : 0 ≤ t) :
    ‖g₀.s9.coordinate (theta, t)‖⁻¹ • g₀.s9.coordinate (theta, t) =
      ‖g₀.s9.coordinate (theta, 0)‖⁻¹ •
        g₀.s9.coordinate (theta, 0) := by
  let gamma : ℝ → cZ := fun s => g₀.s9.coordinate (theta, s)
  let N : ℝ → cZ := fun s => ‖gamma s‖⁻¹ • gamma s
  have kN : ContinuousOn gamma (Set.Icc 0 t) := fun s hs =>
    (jSF g₀ theta hs.1).continuousAt.continuousWithinAt
  have hcont : ContinuousOn N (Set.Icc 0 t) :=
    (kN.norm.inv₀ (fun s hs => norm_ne_zero_iff.mpr
      (ewS g₀ (theta, s) hs.1))).smul kN
  have hbound := norm_sub_le_integral_of_norm_deriv_le_of_le ht hcont
    (show DifferentiableOn ℝ N (Set.Ioo 0 t) from fun s hs =>
      (pDC g₀ theta hs.1).differentiableAt.differentiableWithinAt)
    (Filter.Eventually.of_forall fun s hs => by
      rw [(pDC g₀ theta hs.1).deriv]
      simp)
    (intervalIntegrable_const (c := (0 : ℝ)))
  have heq : N t - N 0 = 0 := by simpa using hbound
  exact sub_eq_zero.mp heq
noncomputable def cCf (g₀ : k5)
    (theta : aZ) : aZ :=
  dUy (g₀.s9.coordinate (theta, 0))
theorem xhA (g₀ : k5)
    (z : amy) (hz : 0 ≤ z.2) :
    g₀.s9.coordinate z =
      auy g₀ (g₀.s9.radius + z.2) •
        (cCf g₀ z.1).1 := by
  have hx := ewS g₀ z hz
  have hx0 := ewS g₀ (z.1, 0) le_rfl
  calc
    _ = ‖g₀.s9.coordinate z‖ •
        (‖g₀.s9.coordinate z‖⁻¹ • g₀.s9.coordinate z) := by
      simp [smul_smul, norm_ne_zero_iff.mpr hx]
    _ = auy g₀ (g₀.s9.radius + z.2) •
        (‖g₀.s9.coordinate (z.1, 0)‖⁻¹ •
          g₀.s9.coordinate (z.1, 0)) := by
      rw [xjs g₀ z.1 hz, pDD g₀ z hz]
    _ = _ := by rw [cCf, iuD _ hx0]
end PoincareMT.adY
end
section
noncomputable section
open Set Bundle
open scoped Manifold ContDiff Topology Bundle
universe u
namespace PoincareMT.M32
theorem xSY
    {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {I : Set ℝ} (hI : IsOpen I) (hcI : IsPreconnected I)
    {X : ℝ → (x : M) → TangentSpace (𝓡 n) x}
    (hX : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n).tangent 1
      (fun z : ℝ × M => (⟨z.2, X z.1 z.2⟩ : TangentBundle (𝓡 n) M)) (I ×ˢ univ))
    {K : Set M} (hzero : ∀ t ∈ I, ∀ x, x ∉ K → X t x = 0)
    {gamma : ℝ → M}
    (kN : ∀ t ∈ I, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 n) gamma t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (gamma t))))
    {s : ℝ} (hs : s ∈ I) : ∀ t ∈ I, gamma t ∈ K ∪ {gamma s} := by
  intro t ht
  by_cases hmem : gamma t ∈ K
  · exact Or.inl hmem
  · have hconst : ∀ r ∈ I, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 n)
        (fun _ : ℝ => gamma t) r
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X r (gamma t))) := by
      intro r hr
      simpa [hzero r hr (gamma t) hmem] using
        (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 n) (gamma t) r)
    have heq := Poincare.Manifold.fCi
      hI hcI hX kN hconst ht rfl hs
    exact Or.inr (mem_singleton_iff.mpr heq.symm)
theorem xSv
    {M : Type u} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {U S₀ S₁ : Set M} (hU : IsOpen U) (bvO : at2 U S₀ S₁) :
    ∃ (e : M ≃ₜ M) (K : Set M), IsCompact K ∧ K ⊆ U ∧
      (∀ x, x ∉ K → e x = x) ∧ e '' S₀ = S₁ ∧ e '' U = U := by
  obtain ⟨F, hF, aQ8, hFU, hleft, hright, gIa, xSZ⟩ :=
    xSQ bvO
  obtain ⟨K, X, hK, hKU, hX, hzero, xS0⟩ :=
    xSL hF aQ8 hU hFU hleft hright
  have hX₁ := hX.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
  have abP : ∀ s : ℝ, s ∈ (univ : Set ℝ) → ∀ (x : M) (a b : ℝ),
      s ∈ Icc a b → Icc a b ⊆ (univ : Set ℝ) →
      ∃ C : Set M, IsCompact C ∧ ∀ I : Set ℝ,
        IsOpen I → Convex ℝ I → s ∈ I → ∀ gamma : ℝ → M, gamma s = x →
          ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) ∞ gamma I →
          (∀ t ∈ I, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) gamma t
            ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (gamma t)))) →
          ∀ t ∈ I ∩ Icc a b, gamma t ∈ C := by
    intro s _ x a b _ _
    refine ⟨K ∪ {x}, hK.union isCompact_singleton, ?_⟩
    intro I hI hcI hs gamma oC _ kN t ht
    have hmem := xSY hI hcI.isPreconnected
      hX₁.contMDiffOn (fun r _ y hy => hzero r y hy) kN hs t ht.1
    simpa only [oC] using hmem
  obtain ⟨E, oC, hsmooth, amZ, _, hinv⟩ :=
    Poincare.Manifold.jdT
      isOpen_univ (convex_univ : Convex ℝ (univ : Set ℝ)) hX.contMDiffOn abP
  have jVO (s : ℝ) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
      (fun z : ℝ × M => E s z.1 z.2) := by
    simpa only [univ_prod_univ, contMDiffOn_univ] using hsmooth s (mem_univ _)
  let e : M ≃ₜ M :=
    { toEquiv :=
        { toFun := E 0 1
          invFun := E 1 0
          left_inv := (hinv 0 (mem_univ _) 1 (mem_univ _)).1
          right_inv := (hinv 0 (mem_univ _) 1 (mem_univ _)).2 }
      continuous_toFun := ((jVO 0).comp
        (contMDiff_const.prodMk contMDiff_id)).continuous
      continuous_invFun := ((jVO 1).comp
        (contMDiff_const.prodMk contMDiff_id)).continuous }
  have hfix (x : M) (hx : x ∉ K) : e x = x := by
    have hconst : ∀ r ∈ (univ : Set ℝ), HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3)
        (fun _ : ℝ => x) r ((1 : ℝ →L[ℝ] ℝ).smulRight (X r x)) := by
      intro r _
      simpa [hzero r x hx] using
        (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 3) x r)
    exact Poincare.Manifold.fCi isOpen_univ
      isPreconnected_univ hX₁.contMDiffOn (amZ 0 (mem_univ _) x) hconst
      (mem_univ 0) (oC 0 (mem_univ _) x) (mem_univ 1)
  have htrace (q : aZ) : e (F (0, q)) = F (1, q) :=
    Poincare.Manifold.fCi isOpen_univ
      isPreconnected_univ hX₁.contMDiffOn (amZ 0 (mem_univ _) (F (0, q)))
      (fun t _ => xS0 t q) (mem_univ 0) (oC 0 (mem_univ _) (F (0, q)))
      (mem_univ 1)
  have aaW : e '' S₀ = S₁ := by
    rw [← gIa, ← xSZ, ← range_comp]
    congr 1
    funext q
    exact htrace q
  refine ⟨e, K, hK, hKU, hfix, aaW, ?_⟩
  apply subset_antisymm
  · rintro y ⟨x, hx, rfl⟩
    by_contra hn
    have hyK : e x ∉ K := fun h => hn (hKU h)
    have he : e x = x := e.injective (hfix (e x) hyK)
    apply hn
    rw [he]
    exact hx
  · intro y hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    by_contra hn
    have hxK : e.symm y ∉ K := fun h => hn (hKU h)
    have he : y = e.symm y := (e.apply_symm_apply y).symm.trans (hfix (e.symm y) hxK)
    exact hn (he ▸ hy)
end PoincareMT.M32
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.zX
variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
theorem pRP (H : zX F T M)
    (g9 : kD.{u}) {t B : ℝ} (ht : t ∈ F.interval)
    (x : (F.slice t).carrier) (hR : (F.connection t).aF x ≤ B) :
    (F.connection t).iQ x ≤ 13 * max B (Real.exp 4) := by
  obtain ⟨k1, k2, k3, h12, h23, asM, hscalar, hnorm⟩ :=
    (F.connection t).eHK
      (g9.acO 3 (F.slice t).carrier (F.metric t) (F.connection t)) x
  have ab5 : 0 < max (-k3) 0 →
      2 * max (-k3) 0 * (Real.log (max (-k3) 0) + Real.log (1 + t) - 3) ≤
        2 * (k1 + k2 + k3) := by
    intro hX
    have h := H.jVy ⟨t, x⟩ ht
    simpa [aO.agn, asM, hscalar,
      uO.scalar] using h (by
        simpa [aO.agn, asM] using hX)
  rw [hscalar] at hR
  exact Poincare.jOH (H.dU2 ht)
    h12 h23 rfl hnorm hR ab5
theorem pRQ (H : zX F T M)
    (g9 : kD.{u}) {t B : ℝ}
    (ht : t ∈ Ico H.reference.kQ T) (x : M) (hR : H.reference.scalar t x ≤ B) :
    (H.reference.flow.connection t).iQ x ≤ 13 * max B (Real.exp 4) := by
  rw [(H.reference.flow.connection t).bj7
    (F.connection t) isOpen_univ (H.reference.aa6 t ht).contMDiffOn
    (fun y _ v w => (H.reference.amg t ht y v w).symm) (mem_univ x)]
  apply H.pRP g9 (H.reference.bwm ht)
  simpa only [H.reference.aBH, a5T.scalar] using hR
theorem l4C (H : zX F T M)
    (g9 : kD.{u}) {x : M} (hx : x ∈ H.reference.anV) :
    ∃ (s K : ℝ) (U : Set M), H.reference.kQ < s ∧ s < T ∧ 0 < K ∧
      IsOpen U ∧ x ∈ U ∧ U ⊆ H.reference.anV ∧
        ∀ t ∈ Ico s T, ∀ y ∈ U,
          (H.reference.flow.connection t).iQ y ≤ K := by
  obtain ⟨s, B, U, hs, hsT, _, hU, hxU, hsub, hbound⟩ :=
    H.gI5 g9 hx
  refine ⟨s, 13 * max B (Real.exp 4), U, hs, hsT, ?_, hU, hxU, hsub, ?_⟩
  · positivity
  · intro t ht y hy
    exact H.pRQ g9 ⟨hs.le.trans ht.1, ht.2⟩ y
      (hbound t ht y hy)
end PoincareMT.zX
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.zX
variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
theorem pRV (H : zX F T M)
    (g9 : kD.{u}) (B : ℝ) :
    ∃ s : ℝ, H.reference.kQ < s ∧ s < T ∧
      ∀ t ∈ Ico s T, {x | H.reference.scalar t x ≤ B} ⊆ H.reference.anV := by
  let K := max (H.r₀⁻¹ ^ 2) B + 1
  have jD : 0 < H.r₀⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr H.cnQ)
  have bS6 : H.r₀⁻¹ ^ 2 ≤ K := by dsimp [K]; linarith [le_max_left (H.r₀⁻¹ ^ 2) B]
  have hBK : B < K := by dsimp [K]; linarith [le_max_right (H.r₀⁻¹ ^ 2) B]
  have hK : 0 < K := jD.trans_le bS6
  let delta := 1 / (4 * (H.awW + 1) * K)
  have hdelta : 0 < delta := by dsimp [delta]; positivity [H.bGd]
  obtain ⟨s, hs, hsT⟩ := exists_between
    (max_lt H.reference.ag9 (sub_lt_self T hdelta))
  have bcL := (le_max_left H.reference.kQ (T - delta)).trans_lt hs
  refine ⟨s, bcL, hsT, ?_⟩
  intro t ht x hx
  have fZa : H.reference.kQ < t := bcL.trans_le ht.1
  have tO : T - t < 1 / (4 * (H.awW + 1) * K) := by
    have := (le_max_right H.reference.kQ (T - delta)).trans_lt hs
    change T - t < delta
    linarith [ht.1]
  apply H.pRI fZa.le ht.2
  intro z hz
  exact (aho.l4A H.bGd.le
    jD bS6 ((H.iy9 g9 x).mono
      (Ico_subset_Ico_left fZa.le)) (hx.trans_lt hBK)
    (fun w hw => H.izc x w ⟨fZa.trans hw.1, hw.2⟩)
    tO z hz).le
theorem xZX (H : zX F T M)
    (g9 : kD.{u}) (B : ℝ) :
    ∃ s : ℝ, H.reference.kQ < s ∧ s < T ∧ ∀ t ∈ Ico s T,
      ∀ x ∉ H.reference.anV, B < H.reference.scalar t x := by
  obtain ⟨s, hs, hsT, hsub⟩ := H.pRV g9 B
  exact ⟨s, hs, hsT, fun t ht x hx => lt_of_not_ge (fun h => hx (hsub t ht h))⟩
theorem pRW (H : zX F T M)
    (g9 : kD.{u}) (B : ℝ) :
    ∃ s : ℝ, H.reference.kQ < s ∧ s < T ∧ ∀ t ∈ Ico s T,
      IsCompact {x | H.reference.scalar t x ≤ B} ∧
        {x | H.reference.scalar t x ≤ B} ⊆ H.reference.anV := by
  let : CompactSpace M := H.pRM
  obtain ⟨s, hs, hsT, hsub⟩ := H.pRV g9 B
  refine ⟨s, hs, hsT, fun t ht => ⟨?_, hsub t ht⟩⟩
  exact (isClosed_le
    (H.pRJ g9 t ⟨hs.le.trans ht.1, ht.2⟩) continuous_const).isCompact
theorem pRX (H : zX F T M)
    (g9 : kD.{u}) (B : ℝ) :
    ∃ A : Set M, IsCompact A ∧ A ⊆ H.reference.anV ∧
      ∀ x : M, (∀ a : ℝ, a < T → ∃ t : ℝ, a < t ∧
        t ∈ Ico H.reference.kQ T ∧ H.reference.scalar t x ≤ B) → x ∈ A := by
  let K := max (H.r₀⁻¹ ^ 2) B + 1
  have jD : 0 < H.r₀⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr H.cnQ)
  have bS6 : H.r₀⁻¹ ^ 2 ≤ K := by dsimp [K]; linarith [le_max_left (H.r₀⁻¹ ^ 2) B]
  have hBK : B < K := by dsimp [K]; linarith [le_max_right (H.r₀⁻¹ ^ 2) B]
  have hK : 0 < K := jD.trans_le bS6
  let delta := 1 / (4 * (H.awW + 1) * K)
  have hdelta : 0 < delta := by dsimp [delta]; positivity [H.bGd]
  obtain ⟨a, ha, haT, hcompact⟩ := H.pRW g9 (2 * K)
  obtain ⟨s, hs, hsT⟩ := exists_between (max_lt haT (sub_lt_self T hdelta))
  have has : a < s := (le_max_left a (T - delta)).trans_lt hs
  have bcL : H.reference.kQ < s := ha.trans has
  have tO : T - s < delta := by
    have := (le_max_right a (T - delta)).trans_lt hs
    linarith
  refine ⟨{x | H.reference.scalar s x ≤ 2 * K},
    (hcompact s ⟨has.le, hsT⟩).1, (hcompact s ⟨has.le, hsT⟩).2, ?_⟩
  intro x hx
  obtain ⟨t, hst, ht, hscalar⟩ := hx s hsT
  have xZY : ContinuousOn (fun z => H.reference.scalar z x) (Icc s t) :=
    (H.iy9 g9 x).mono
      (fun z hz => ⟨bcL.le.trans hz.1, hz.2.trans_lt ht.2⟩)
  have h := aho.pRS
    H.bGd.le jD bS6 xZY (hscalar.trans_lt hBK)
    (fun z hz => H.izc x z
      ⟨bcL.trans hz.1, hz.2.trans ht.2⟩)
    ((sub_le_sub_right ht.2.le s).trans_lt tO) s ⟨le_rfl, hst.le⟩
  exact h.le
end PoincareMT.zX
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.nJ
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T3Space M]
  {g : RiemannianMetric 3 M} (N : nJ g)
theorem wTl
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (hdelta : N.epsilon < epsilon)
    (cQ : N.epsilon ≤ 1 / 8)
    (jg : N.tZ.scale ≤ (9 / 8 : ℝ) * N.j9.scale) :
    N.tZ.region (-epsilon⁻¹) epsilon⁻¹ ⊆
      N.awn (2 / epsilon - N.epsilon⁻¹) := by
  let c : ℝ := -N.epsilon⁻¹ + epsilon⁻¹ / 16
  let d : ℝ := -N.epsilon⁻¹ + epsilon⁻¹ / 8
  let b : ℝ := 2 / epsilon - N.epsilon⁻¹
  have hi : 0 < epsilon⁻¹ := inv_pos.mpr hepsilon
  have hinv : epsilon⁻¹ < N.epsilon⁻¹ := by
    simpa only [one_div] using one_div_lt_one_div_of_lt N.epsilon_pos hdelta
  have hc : -N.epsilon⁻¹ < c := by dsimp [c]; linarith
  have hcd : c < d := by dsimp [c, d]; linarith
  have hdb : d < b := by dsimp [d, b]; simp only [div_eq_mul_inv]; linarith
  have hb : b < N.epsilon⁻¹ := by dsimp [b]; rw [div_eq_mul_inv]; linarith
  have o8 : b - d = (15 / 8 : ℝ) * epsilon⁻¹ := by dsimp [b, d]; ring
  have heB : N.tZ.epsilon ≤ 1 / 8 := by rwa [N.aA0]
  have heE : N.j9.epsilon ≤ 1 / 8 := by rwa [N.afa]
  intro x hx
  let q := (N.tZ.dD x).1
  let z := (N.tZ.dD x).2
  let γ : ℝ → M := fun t => N.tZ.cO (q, t * z)
  have hz : z ∈ Ioo (-N.tZ.epsilon⁻¹) N.tZ.epsilon⁻¹ :=
    (N.tZ.aa3 x hx.1).2
  have cy5 : |z| < epsilon⁻¹ := abs_lt.mpr hx.2
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc (0 : ℝ) 1) :=
    (N.tZ.wTf q hz).of_le (by simp)
  have wTm : MapsTo γ (Icc (0 : ℝ) 1) N.carrier := by
    intro t ht
    exact N.aEz (N.tZ.a4z
      (N.tZ.lOy hz ht))
  have hγ0 : γ 0 ∈ N.vQ := by
    apply (PoincareMT.nJ.brh.boX N)
    rw [N.ar5, N.tZ.amF]
    exact ⟨(q, 0), ⟨mem_univ _, rfl⟩, by simp [γ]⟩
  have hγ1 : γ 1 = x := by
    simpa only [γ, one_mul] using N.tZ.aif hx.1
  by_contra hout
  obtain ⟨t, ht, cW, _⟩ := hγ.continuousOn.ir4 zero_le_one
    (N.cuR (hc.trans (hcd.trans hdb)) hb)
    (Or.inl hγ0) (hγ1.symm ▸ hout)
  have hA : 0 < (5 / 4 : ℝ) / N.j9.scale :=
    div_pos (by norm_num) N.j9.iO
  have avZ := N.puy hA.le
    (fun _ hy v => N.j9.wTn heE hy v)
    hc hcd hdb hb ht.1.le (hγ.mono (Icc_subset_Icc_right ht.2))
    (wTm.mono_left (Icc_subset_Icc_right ht.2)) hγ0 cW
  have hmono : g.pathELength γ 0 t ≤ g.pathELength γ 0 1 := by
    let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    exact Manifold.pathELength_mono le_rfl ht.2
  have uj : g.pathELength γ 0 1 ≤
      ENNReal.ofReal ((5 / 4 : ℝ) * N.tZ.scale * |z|) :=
    N.tZ.wTg heB q hz
  have hreal : ((5 / 4 : ℝ) / N.j9.scale) *
      ((5 / 4 : ℝ) * N.tZ.scale * |z|) < b - d := by
    have hnorm := mul_le_mul_of_nonneg_right jg (abs_nonneg z)
    have hmul := mul_le_mul_of_nonneg_left hnorm
      (div_nonneg (by norm_num : (0 : ℝ) ≤ 25 / 16) N.j9.iO.le)
    have hcancel : ((25 / 16 : ℝ) / N.j9.scale) *
        ((9 / 8 : ℝ) * N.j9.scale * |z|) = (225 / 128 : ℝ) * |z| := by
      field_simp [N.j9.iO.ne']
      ring
    rw [hcancel] at hmul
    rw [o8]
    have heq : ((5 / 4 : ℝ) / N.j9.scale) *
        ((5 / 4 : ℝ) * N.tZ.scale * |z|) =
        ((25 / 16 : ℝ) / N.j9.scale) * (N.tZ.scale * |z|) := by ring
    rw [heq]
    nlinarith
  have hstrict : ENNReal.ofReal ((5 / 4 : ℝ) / N.j9.scale) *
      ENNReal.ofReal ((5 / 4 : ℝ) * N.tZ.scale * |z|) <
        ENNReal.ofReal (b - d) := by
    rw [← ENNReal.ofReal_mul hA.le]
    exact (ENNReal.ofReal_lt_ofReal_iff (sub_pos.mpr hdb)).mpr hreal
  have aaj := avZ.trans (mul_le_mul' le_rfl (hmono.trans uj))
  exact not_lt_of_ge aaj hstrict
end PoincareMT.nJ
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT
variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) ∞ X]
  {h : RiemannianMetric 3 X}
theorem wSZ (D : aO h)
    {V : Set X} (hne : V.Nonempty) {a b : ℝ}
    (hb : ∀ x ∈ V, a ≤ D.aF x ∧ D.aF x ≤ b) :
    a ≤ aem h D V ∧ aem h D V ≤ b := by
  obtain ⟨x, hx⟩ := hne
  have hbounded : BddAbove (range (fun z : V => D.aF z.1)) := by
    refine ⟨b, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact (hb z.1 z.2).2
  refine ⟨(hb x hx).1.trans (le_csSup hbounded ⟨⟨x, hx⟩, rfl⟩), ?_⟩
  exact csSup_le ⟨_, ⟨⟨x, hx⟩, rfl⟩⟩ (by
    rintro _ ⟨z, rfl⟩
    exact (hb z.1 z.2).2)
end PoincareMT
namespace PoincareMT.nJ
variable {M X : Type*} [TopologicalSpace M] [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ X]
  [MeasurableSpace M] [BorelSpace M] [T3Space M] [SecondCountableTopology M]
  [MeasurableSpace X] [BorelSpace X] [T3Space X]
  {g : RiemannianMetric 3 M} (N : nJ g)
theorem wS0
    {C K : ℝ} (hC1 : 1 ≤ C) (hC : N.aan ≤ C)
    (hK : nD.ebB C < K)
    {o : M} (ho : o ∈ N.carrier) (hnormal : N.connection.aF o = 1)
    (h : RiemannianMetric 3 X) (D : aO h)
    (e : OpenPartialHomeomorph M X) {b : ℝ}
    (hb : -N.epsilon⁻¹ < b) (hb' : b < N.epsilon⁻¹)
    (hsource : N.awn b ⊆ e.source)
    (hf : ContMDiffOn (𝓡 3) (𝓡 3) 1 e e.source)
    (hbound : ∀ x ∈ e.source, ∀ v : TangentSpace (𝓡 3) x,
      h.cV (e x) (mfderiv (𝓡 3) (𝓡 3) e x v) ≤ 2 * g.cV x v)
    (hscalar : ∀ x ∈ N.awn b,
      |D.aF (e x) - N.connection.aF x| ≤ (2 * C)⁻¹)
    (awQ : ∀ x ∈ N.awn b,
      |aje h D (e x) - aje g N.connection x| ≤ 1)
    (ay2 : ∀ x ∈ N.awn b,
      |(D.laplacian D.aF (e x) + 2 * D.z6 (e x)) -
        (N.connection.laplacian N.connection.aF x +
          2 * N.connection.z6 x)| ≤ 1) :
    let V := e '' N.awn b
    (∀ x ∈ V, 0 < D.aF x) ∧
    aog h V < ENNReal.ofReal
      (K * aem h D V ^ (-1 / 2 : ℝ)) ∧
    (∃ bound : ℝ, bound < K ∧ ∀ x ∈ V, ∀ y ∈ V,
      D.aF y ≤ bound * D.aF x) ∧
    m7 h V < ENNReal.ofReal K *
      ENNReal.ofReal (aem h D V ^ (-3 / 2 : ℝ)) ∧
    (∃ bound : ℝ, bound < K ∧ ∀ x ∈ V,
      aje h D x ≤ bound * D.aF x ^ (3 / 2 : ℝ)) ∧
    (∃ bound : ℝ, bound < K ∧ ∀ x ∈ V,
      |D.laplacian D.aF x + 2 * D.z6 x| ≤
        bound * D.aF x ^ 2) := by
  let V := e '' N.awn b
  let S := aem h D V
  have hCpos : 0 < C := zero_lt_one.trans_le hC1
  have hKpos := (nD.puj hCpos.le).trans hK
  have j4 := nD.pui hCpos.le
  have ae5 := N.pus hC1 hC ho hnormal D e
    (N.dpX b) hscalar
  have hne : V.Nonempty := by
    obtain ⟨x, hx⟩ := N.aA1
    have hxY : x ∈ N.vQ := interior_subset (N.ar6 ▸ hx)
    exact ⟨e x, ⟨x, Or.inl hxY, rfl⟩⟩
  have hS := wSZ D hne ae5
  have aAO : 0 < S := (inv_pos.mpr (by positivity : 0 < 2 * C)).trans_le hS.1
  have aoK (p : ℝ) (hp : 0 ≤ p) : 1 ≤ (2 * C) ^ p * S ^ (-p) := by
    rw [Real.rpow_neg aAO.le, ← div_eq_mul_inv]
    apply (le_div_iff₀ (Real.rpow_pos_of_pos aAO p)).mpr
    simpa only [one_mul] using Real.rpow_le_rpow aAO.le hS.2 hp
  have wS1 : 4 * C ≤ K * S ^ (-1 / 2 : ℝ) := by
    calc
      _ ≤ (4 * C) * ((2 * C) ^ (1 / 2 : ℝ) * S ^ (-(1 / 2 : ℝ))) :=
        le_mul_of_one_le_right (by positivity) (aoK _ (by norm_num))
      _ = (4 * C * (2 * C) ^ (1 / 2 : ℝ)) * S ^ (-1 / 2 : ℝ) := by ring
      _ ≤ K * S ^ (-1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right (j4.2.1.trans hK).le (Real.rpow_nonneg aAO.le _)
  have wS2 : 8 * C ≤ K * S ^ (-3 / 2 : ℝ) := by
    calc
      _ ≤ (8 * C) * ((2 * C) ^ (3 / 2 : ℝ) * S ^ (-(3 / 2 : ℝ))) :=
        le_mul_of_one_le_right (by positivity) (aoK _ (by norm_num))
      _ = (8 * C * (2 * C) ^ (3 / 2 : ℝ)) * S ^ (-3 / 2 : ℝ) := by ring
      _ ≤ K * S ^ (-3 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right (j4.2.2.1.trans hK).le (Real.rpow_nonneg aAO.le _)
  refine ⟨fun x hx => (inv_pos.mpr (by positivity : 0 < 2 * C)).trans_le (ae5 x hx).1,
    ?_, ⟨(2 * C) ^ 2, j4.1.trans hK, ?_⟩, ?_,
    ⟨_, j4.2.2.2.1.trans hK, ?_⟩, ⟨_, j4.2.2.2.2.trans hK, ?_⟩⟩
  · exact (N.wSV hC ho hnormal h e hb hb'
      (hf.mono hsource) (fun x hx => hbound x (hsource hx))).trans_le
      (ENNReal.ofReal_le_ofReal wS1)
  · intro x hx y hy
    have hm : 1 ≤ 2 * C * D.aF x :=
      (inv_le_iff_one_le_mul₀' (by positivity : 0 < 2 * C)).mp (ae5 x hx).1
    calc
      _ ≤ 2 * C := (ae5 y hy).2
      _ ≤ (2 * C) * (2 * C * D.aF x) :=
        le_mul_of_one_le_right (by positivity) hm
      _ = _ := by ring
  · rw [← ENNReal.ofReal_mul hKpos.le]
    exact (N.wSX hC ho hnormal h e hb hb' hsource hf hbound).trans_le
      (ENNReal.ofReal_le_ofReal wS2)
  · exact N.wS3 hC1 hC ho hnormal D e
      (N.dpX b) (fun x hx => (ae5 x hx).1) awQ
  · exact N.wS4 hC1 hC ho hnormal D e
      (N.dpX b) (fun x hx => (ae5 x hx).1) ay2
end PoincareMT.nJ
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.nJ
variable {M X : Type*} [TopologicalSpace M] [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T3Space M]
  {m : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  [T3Space X] {g : RiemannianMetric 3 M} (N : nJ g)
theorem wSE
    (h : RiemannianMetric m X) (e : OpenPartialHomeomorph M X)
    (hf : ContMDiffOn (𝓡 3) (𝓡 m) 1 e e.source)
    (hi : ContMDiffOn (𝓡 m) (𝓡 3) 1 e.symm e.target)
    {c d b A r : ℝ} (hc : -N.epsilon⁻¹ < c) (hcd : c < d) (hdb : d < b)
    (hb : b < N.epsilon⁻¹) (hA : 0 < A)
    (w7 : closure (N.awn b) ⊆ e.source)
    (hbound : ∀ x ∈ closure (N.awn b), ∀ v : TangentSpace (𝓡 3) x,
      g.cV x v ≤ A * h.cV (e x) (mfderiv (𝓡 3) (𝓡 m) e x v))
    (tO : (2 / N.j9.scale) * A * r ≤ b - d)
    {o : M} (ho : o ∈ N.vQ) :
    h.ball (e o) r ⊆ e '' N.awn b := by
  have hb0 := hc.trans (hcd.trans hdb)
  have hK := N.ewe hb0 hb
  have hsource : N.awn b ⊆ e.source := subset_closure.trans w7
  have hoW : o ∈ N.awn b := Or.inl ho
  have himage := (OpenPartialHomeomorph.brh.dUd e) hsource
  have hopen := e.isOpen_image_of_subset_source (N.cuR hb0 hb) hsource
  intro z hz
  by_contra byN
  obtain ⟨γ, hγ0, hγ1, hγ, hlen, _⟩ := h.cY5 (e o) z hz
  obtain ⟨t, ht, cW, aeP⟩ := hγ.continuousOn.ir4 zero_le_one
    hopen (hγ0.symm ▸ mem_image_of_mem e hoW) (hγ1.symm ▸ byN)
  have hcl : MapsTo γ (Icc (0 : ℝ) t) (closure (e '' N.awn b)) := by
    intro u hu
    rcases hu.2.eq_or_lt with he | he
    · subst u
      exact frontier_subset_closure cW
    · exact subset_closure (aeP u ⟨hu.1, he⟩)
  have htarget : MapsTo γ (Icc (0 : ℝ) t) e.target := fun u hu =>
    e.puk hK.1 w7 (hcl hu)
  let η : ℝ → M := e.symm ∘ γ
  have hηK : MapsTo η (Icc (0 : ℝ) t) (closure (N.awn b)) := fun u hu =>
    (himage.closure.symm_apply_mem_iff (htarget hu)).mpr (hcl hu)
  have hη : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) 1 η (Icc (0 : ℝ) t) :=
    hi.comp (hγ.mono (Icc_subset_Icc_right ht.2)) htarget
  have hη0 : η 0 = o := by
    change e.symm (γ 0) = o
    rw [hγ0, e.left_inv (hsource hoW)]
  have hηt : η t ∈ frontier (N.awn b) :=
    (himage.frontier.symm_apply_mem_iff (htarget ⟨ht.1.le, le_rfl⟩)).mpr cW
  have avZ := N.pul hc hcd hdb hb ht.1.le hη
    (fun u hu => hK.2 (hηK hu)) (hη0.symm ▸ ho) hηt
  have uj : g.pathELength η 0 t ≤ ENNReal.ofReal A * h.pathELength γ 0 t := by
    apply g.irY h η γ 0 t hA.le
    intro u hu
    have hu' : u ∈ Icc (0 : ℝ) t := ⟨hu.1.le, hu.2.le⟩
    have hiu := ((hi (γ u) (htarget hu')).contMDiffAt
      (e.open_target.mem_nhds (htarget hu'))).mdifferentiableAt (by simp)
    have hγu := ((hγ u ⟨hu.1.le, hu.2.le.trans ht.2⟩).contMDiffAt
      (Icc_mem_nhds hu.1 (hu.2.trans_le ht.2))).mdifferentiableAt (by simp)
    change g.cV (η u) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (e.symm ∘ γ) u 1) ≤ _
    rw [mfderiv_comp_apply u hiu hγu]
    exact g.flU h e hf hi (htarget hu')
      (hbound (η u) (hηK hu')) _
  have hmono : h.pathELength γ 0 t ≤ h.pathELength γ 0 1 := by
    let : Bundle.RiemannianBundle (TangentSpace (𝓡 m) : X → Type _) :=
      ⟨h.toRiemannianMetric⟩
    exact Manifold.pathELength_mono le_rfl ht.2
  have hunit : 0 < 2 / N.j9.scale := div_pos (by norm_num) N.j9.iO
  have hcoef : 0 < (2 / N.j9.scale) * A := mul_pos hunit hA
  have hstrict : ENNReal.ofReal (2 / N.j9.scale) *
      (ENNReal.ofReal A * h.pathELength γ 0 1) < ENNReal.ofReal (b - d) := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul hunit.le]
    calc
      _ < ENNReal.ofReal ((2 / N.j9.scale) * A) * ENNReal.ofReal r :=
        ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hcoef).ne'
          ENNReal.ofReal_ne_top hlen
      _ = ENNReal.ofReal ((2 / N.j9.scale) * A * r) :=
        (ENNReal.ofReal_mul hcoef.le).symm
      _ ≤ ENNReal.ofReal (b - d) := ENNReal.ofReal_le_ofReal tO
  have aaj := avZ.trans (mul_le_mul' le_rfl
    (uj.trans (mul_le_mul' le_rfl hmono)))
  exact not_lt_of_ge aaj hstrict
end PoincareMT.nJ
end
section
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.nD
open M04
variable {n : ℕ}
set_option maxHeartbeats 800000 in
theorem gwP
    {g : RiemannianMetric n (EuclideanSpace ℝ (Fin n))} (D : aO g)
    (x : EuclideanSpace ℝ (Fin n)) (m : ℝ)
    (hmin : ∀ p ∈ a7S n,
      m ≤ D.jW x p.1 p.2 p.1 p.2 / aj1 g x p.1 p.2)
    (u v : TangentSpace (𝓡 n) x) :
    m * aj1 g x u v ≤ D.jW x u v u v := by
  let f : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] TangentSpace (𝓡 n) x :=
    { toFun := fun v => v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine lMO D x f Function.surjective_id m ?_ u v
  intro p q hp hq hpq
  have hmem : (p, q) ∈ a7S n := ⟨hp, hq, hpq⟩
  exact (le_div_iff₀ (cAr g x p q
    (gFj hmem))).mp (hmin (p, q) hmem)
set_option maxHeartbeats 800000 in
theorem lN3 {J : Set ℝ}
    (F : bY n (EuclideanSpace ℝ (Fin n)) J) :
    ContinuousOn (fun z : ℝ × (EuclideanSpace ℝ (Fin n) ×
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) =>
      (F.connection z.1).jW z.2.1 z.2.2.1 z.2.2.2 z.2.2.1 z.2.2.2 /
        aj1 (F.metric z.1) z.2.1 z.2.2.1 z.2.2.2)
      (J ×ˢ (univ ×ˢ a7S n)) := by
  have hsymm (x v : EuclideanSpace ℝ (Fin n)) :
      (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) 0).symmL ℝ x v =
        v := by
    rw [TangentBundle.symmL_model_space]
    rfl
  have h : ContinuousOn (fun z : (ℝ × EuclideanSpace ℝ (Fin n)) ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) =>
    (F.connection z.1.1).jW z.1.2 z.2.1 z.2.2 z.2.1 z.2.2 /
      aj1 (F.metric z.1.1) z.1.2 z.2.1 z.2.2)
      ((J ×ˢ univ) ×ˢ a7S n) := by
    simpa only [hsymm, TangentBundle.trivializationAt_baseSet, chartAt_self_eq,
      OpenPartialHomeomorph.refl_source] using
      fMS F (0 : EuclideanSpace ℝ (Fin n))
  exact h.comp ((continuous_fst.prodMk continuous_snd.fst).prodMk
    continuous_snd.snd).continuousOn (fun z hz => ⟨⟨hz.1, mem_univ _⟩, hz.2.2⟩)
end PoincareMT.nD
end
section
open Set
open scoped Manifold ContDiff
namespace PoincareMT.nD
theorem wZm
    {g : RiemannianMetric 3 cZ} (e : ahQ g)
    (s : ℝ) (hs : -3 < s) {K : Set cZ} (hK : IsCompact K)
    (hKU : K ⊆ aoG e) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ x ∈ K,
      norm (E := cZ →L[ℝ] cZ)
        (mfderiv (𝓡 3) (𝓡 3) (amH e s) x) ≤ M ∧
      norm (E := cZ →L[ℝ] cZ)
        (mfderiv (𝓡 3) (𝓡 3) (amH e s) x).inverse ≤ M := by
  let L : cZ → cZ →L[ℝ] cZ :=
    fun x => fderiv ℝ (amH e s) x
  have hc : ContinuousOn L (aoG e) :=
    (dcW e hs).contDiffOn.continuousOn_fderiv_of_isOpen
      (aj6 e) (by decide)
  have hi (x : cZ) (hx : x ∈ aoG e) : (L x).IsInvertible := by
    simpa only [L, mfderiv_eq_fderiv] using fU6 e hs hx
  have hci : ContinuousOn (fun x => (L x).inverse) (aoG e) := by
    intro x hx
    exact ((hi x hx).contDiffAt_map_inverse (n := 1)).continuousAt.comp_continuousWithinAt (hc x hx)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hc.mono hKU)
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn (hci.mono hKU)
  refine ⟨max 1 (max B D), le_max_left _ _, ?_⟩
  intro x hx
  constructor
  · simpa only [L, mfderiv_eq_fderiv] using
      (hB x hx).trans ((le_max_left B D).trans (le_max_right 1 _))
  · simpa only [L, mfderiv_eq_fderiv] using
      (hD x hx).trans ((le_max_right B D).trans (le_max_right 1 _))
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency true
universe u
namespace PoincareMT
theorem ac5I : esr.{u} := by
  refine ⟨?_⟩
  intro M _ _ _ _ _ _ _
  refine ⟨⟨?_⟩⟩
  intro S
  refine ⟨Topology.a41.ac5J S, ?_⟩
  intro hconn
  apply Topology.a41.ac5K S
  simpa only [Set.compl_eq_univ_sdiff] using hconn.isPreconnected
end PoincareMT
end
