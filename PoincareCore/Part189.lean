/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UniformSpace.OfCompactT2
import PoincareCore.Part183
import PoincareCore.Part182
import PoincareCore.Part185
import PoincareCore.Part186
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => ContinuousOn
local notation:max "Qd" => ChartedSpace
local notation:max "Qe" => IsManifold
local notation:max "Qf" => TangentSpace
local notation:max "Qg" => ContMDiffOn
local notation:max "Qh" => ContMDiff
local notation:max "Qi" => NormedAddCommGroup
local notation:max "Qj" => Continuous
local notation:max "Qk" => ConnectedSpace
local notation:max "Ql" => OpenPartialHomeomorph
local notation:max "Qm" => ContDiffAt
local notation:max "Qn" => NormedSpace
local notation:max "Qo" => ContMDiffAt
local notation:max "Qp" => MeasurableSpace
local notation:max "Qq" => PreconnectedSpace
local notation:max "Qr" => IsCompact
local notation:max "Qs" => DifferentiableAt
local notation:max "Qt" => HasCompactSupport
local notation:max "Qu" => ContDiffOn
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.dVv.measurableSpace Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU
section
set_option backward.isDefEq.respectTransparency true
set_option maxSynthPendingDepth 8
open scoped BigOperators
namespace PoincareMT.nD
open aDt
theorem wUs {n dH dA dS : ℕ}
    (qH : FH n ≃L[ℝ] Qa ℝ (Fin dH))
    (qA : FA n ≃L[ℝ] Qa ℝ (Fin dA))
    (qS : FS n ≃L[ℝ] Qa ℝ (Fin dS)) {m : ℝ} (hm : 0 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : V n →L[ℝ] V n), L.IsInvertible → ‖L‖ ≤ m → ‖L.inverse‖ ≤ m →
      ∀ (H H' : FH n) (A A' : FA n) (S S' : FS n),
        (∀ u v, H u v = H' (L u) (L v)) →
        (∀ u v, A u v = L.inverse (A' (L u) (L v))) →
        (∀ u v w, S u v w = L.inverse (S' (L u) (L v) (L w))) →
        (∑ i, qH H' i ^ 2) + (∑ i, qA A' i ^ 2) + (∑ i, qS S' i ^ 2) ≤
          C * ((∑ i, qH H i ^ 2) + (∑ i, qA A i ^ 2) + (∑ i, qS S i ^ 2)) := by
  obtain ⟨C, hC, hbound⟩ := lOU qH qA qS hm
  refine ⟨C, hC, ?_⟩
  intro L hi hL hLi H H' A A' S S' hH hA hS
  apply hbound L.inverse hLi (by rwa [hi.inverse_inverse]) H' H A' A S' S
  · intro u v
    simpa only [hi.self_apply_inverse] using (hH (L.inverse u) (L.inverse v)).symm
  · intro u v
    simp only [hi.inverse_inverse, hA, hi.self_apply_inverse]
  · intro u v w
    simp only [hi.inverse_inverse, hS, hi.self_apply_inverse]
end PoincareMT.nD
end
section
set_option maxSynthPendingDepth 8
open scoped BigOperators
namespace PoincareMT.nD.aDt
noncomputable def lOd {n : ℕ} (l j k m : Fin n) : FS n →L[ℝ] ℝ where
  toFun R := raw R l j k m
  map_add' R S := by simp only [raw, map_add, add_apply]
  map_smul' r R := by simp only [raw, map_smul, smul_apply, RingHom.id_apply]
  cont := by unfold raw; fun_prop
theorem wRE {n dS : ℕ}
    (qS : FS n ≃L[ℝ] Qa ℝ (Fin dS)) (S : FS n) (l j k m : Fin n) :
    raw S l j k m = ∑ beta : Fin dS,
      raw (qS.symm (EuclideanSpace.single beta 1)) l j k m * qS S beta := by
  simpa only [lOd, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
    AddHom.coe_mk, smul_eq_mul, mul_comm] using
      (lOd l j k m).toLinearMap.jPD qS S
theorem wRF
    {E : Type*} [Qi E] [Qn ℝ E] {n dS : ℕ}
    (qS : FS n ≃L[ℝ] Qa ℝ (Fin dS)) {S : E → FS n} {x : E}
    (hS : Qs ℝ S x) (v : E) (l j k m : Fin n) :
    fderiv ℝ (fun y => raw (S y) l j k m) x v =
      ∑ beta : Fin dS, raw (qS.symm (EuclideanSpace.single beta 1)) l j k m *
        fderiv ℝ (fun y => qS (S y) beta) x v := by
  have hleft := congrArg (fun L => L v)
    ((lOd l j k m).hasFDerivAt.comp x hS.hasFDerivAt).fderiv
  have hright (beta : Fin dS) :
      fderiv ℝ (fun y => qS (S y) beta) x v = qS (fderiv ℝ S x v) beta := by
    let L : FS n →L[ℝ] ℝ := (EuclideanSpace.proj beta).comp qS.toContinuousLinearMap
    exact congrArg (fun A => A v) (L.hasFDerivAt.comp x hS.hasFDerivAt).fderiv
  change fderiv ℝ (fun y => raw (S y) l j k m) x v = raw (fderiv ℝ S x v) l j k m at hleft
  rw [hleft]
  simp_rw [hright]
  exact wRE qS _ l j k m
theorem wRG {n dS : ℕ}
    (qS : FS n ≃L[ℝ] Qa ℝ (Fin dS)) {S : V n → FS n} {x : V n}
    (hS : Qs ℝ S x) (i j k : Fin n) :
    (∑ l : Fin n, fderiv ℝ (fun y => raw (S y) l l j k) x (EuclideanSpace.single i 1)) =
      fVs qS
        (fun beta => fderiv ℝ (fun y => qS (S y) beta.1) x
          (EuclideanSpace.single beta.2 1)) i j k := by
  simp_rw [wRF qS hS]
  dsimp only [fVs, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul]
end PoincareMT.nD.aDt
end
section
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.nD
open aaI aaI.Bootstrap
def bTS (n m : ℕ) :
    Set (Jet (Qa ℝ (Fin n)) (aaT n) (2 + m)) :=
  (aR2 2 m) ⁻¹' boI n
theorem dEk (n m : ℕ) : IsOpen (bTS n m) :=
  (bAv n).preimage (aR2 2 m).continuous
noncomputable def dUc (n : ℕ) : (m : ℕ) →
    Jet (Qa ℝ (Fin n)) (aaT n) (2 + m) →
      (Fin (4 + m) → Fin n) → ℝ
  | 0 => fun J I => aY3 (aEy n J)
      (EuclideanSpace.basisFun (Fin n) ℝ (I 0)) (EuclideanSpace.basisFun (Fin n) ℝ (I 1))
      (EuclideanSpace.basisFun (Fin n) ℝ (I 2)) (EuclideanSpace.basisFun (Fin n) ℝ (I 3))
  | m + 1 => by
      classical
      exact fun J I =>
        (bdv (2 + m) (dUc n m) J
          (EuclideanSpace.basisFun (Fin n) ℝ (I 0))) (Fin.tail I) -
        ∑ i : Fin (4 + m), ∑ a : Fin n,
          EuclideanSpace.proj a (aKk
            (aEy n (aR2 2 (m + 1) J))
            (EuclideanSpace.basisFun (Fin n) ℝ (I 0))
            (EuclideanSpace.basisFun (Fin n) ℝ (Fin.tail I i))) *
          dUc n m (truncate (2 + m) J) (Function.update (Fin.tail I) i a)
set_option synthInstance.maxHeartbeats 400000 in
theorem ptz (n m : ℕ) :
    Qu ℝ ∞ (dUc n m) (bTS n m) := by
  classical
  induction m with
  | zero =>
      apply contDiffOn_pi.mpr
      intro I J hJ
      change ((aEy n J).1).IsInvertible at hJ
      exact ((d8l hJ _ _ _ _).comp J
        (aEy n).contDiff.contDiffAt).contDiffWithinAt
  | succ m ih =>
      have hp := lNX (dEk n m) ih
      have hbase : Qu ℝ ∞
          (fun J => dUc n m (truncate (2 + m) J))
          (bTS n (m + 1)) :=
        ih.comp (truncate (E := Qa ℝ (Fin n)) (V := aaT n)
          (2 + m)).contDiff.contDiffOn (fun _ h => h)
      apply contDiffOn_pi.mpr
      intro I
      apply (contDiffOn_pi.mp (hp.clm_apply contDiffOn_const) (Fin.tail I)).sub
      apply ContDiffOn.sum
      intro i _
      apply ContDiffOn.sum
      intro a _
      apply ContDiffOn.mul _ (contDiffOn_pi.mp hbase (Function.update (Fin.tail I) i a))
      intro J hJ
      have hΓ : Qm ℝ ∞ (fun K => aKk
          (aEy n (aR2 2 (m + 1) K))
          (EuclideanSpace.basisFun (Fin n) ℝ (I 0))
          (EuclideanSpace.basisFun (Fin n) ℝ (Fin.tail I i))) J := by
        have r8 : Qm ℝ ∞
            (fun K => aEy n (aR2 2 (m + 1) K)) J :=
          ((aEy n).comp (aR2 2 (m + 1))).contDiff.contDiffAt
        have h := (fUK hJ
          (u := fun _ => EuclideanSpace.basisFun (Fin n) ℝ (I 0))
          (v := fun _ => EuclideanSpace.basisFun (Fin n) ℝ (Fin.tail I i))
          contDiffAt_const contDiffAt_const).comp J r8
        convert! h using 1
      exact ((EuclideanSpace.proj a).contDiff.contDiffAt.comp J hΓ).contDiffWithinAt
end PoincareMT.nD
end
section
set_option maxSynthPendingDepth 8
open Set
open scoped BigOperators
namespace PoincareMT.nD.aDt
theorem wQQ
    {X : Type*} [Qb X] {K : Set X} (hK : Qr K)
    {n dH dA dS : ℕ}
    (qH : FH n ≃L[ℝ] Qa ℝ (Fin dH))
    (qA : FA n ≃L[ℝ] Qa ℝ (Fin dA))
    (qS : FS n ≃L[ℝ] Qa ℝ (Fin dS))
    {I0 I1 : X → Inverse n} {gamma : X → Gamma n} {R1 : X → Raw n} {kp : X → bdU n}
    (hI0 : Qc I0 K) (hI1 : Qc I1 K)
    (kN : ∀ i j l, Qc (fun p => gamma p i j l) K)
    (hR1 : ∀ l j k m, Qc (fun p => R1 p l j k m) K)
    (hkp : ∀ d l j k m, Qc (fun p => kp p d l j k m) K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ K, ∀ H : FH n, ∀ A : FA n, ∀ S : FS n,
      (∑ alpha : Fin dS, ∑ i : Fin n,
        cbW qS
          (ewl (I0 p) (I1 p) (gamma p) (R1 p) (kp p) H A S i) alpha ^ 2) ≤
        C * ((∑ j, qH H j ^ 2) + (∑ j, qA A j ^ 2) + (∑ j, qS S j ^ 2)) := by
  classical
  let con : bdU n →ₗ[ℝ] (Fin dS × Fin n → ℝ) :=
    LinearMap.pi (fun alpha => ((LinearMap.proj alpha.1).comp (cbW qS)).comp
      (LinearMap.proj alpha.2))
  let LH : X → FH n →ₗ[ℝ] (Fin dS × Fin n → ℝ) :=
    fun p => con.comp (gFC (I0 p) (I1 p) (kp p))
  let LA : X → FA n →ₗ[ℝ] (Fin dS × Fin n → ℝ) :=
    fun p => con.comp (cO3 (I0 p) (R1 p))
  let LS : X → FS n →ₗ[ℝ] (Fin dS × Fin n → ℝ) :=
    fun p => con.comp (gFD (I0 p) (gamma p))
  obtain ⟨C, hC, hbound⟩ := lNM hK qH qA qS LH LA LS
    (fun H alpha => flR qS
      (fun l j k m => ptc hI0 hI1 hkp H alpha.2 l j k m) alpha.1)
    (fun A alpha => flR qS
      (fun l j k m => ptd hI0 hR1 A alpha.2 l j k m) alpha.1)
    (fun S alpha => flR qS
      (fun l j k m => pte hI0 kN S alpha.2 l j k m) alpha.1)
  refine ⟨C, hC, fun p hp H A S => ?_⟩
  have h := (hbound p hp H A S).1
  have hvalue (alpha : Fin dS × Fin n) : LH p H alpha + LA p A alpha + LS p S alpha =
      cbW qS
        (ewl (I0 p) (I1 p) (gamma p) (R1 p) (kp p) H A S alpha.2)
          alpha.1 := by
    rw [ptb]
    simp only [LH, LA, LS, con, LinearMap.comp_apply, LinearMap.pi_apply,
      LinearMap.proj_apply, Pi.add_apply, map_add]
  simp_rw [hvalue] at h
  simpa only [Fintype.sum_prod_type] using h
end PoincareMT.nD.aDt
end
section
set_option maxSynthPendingDepth 8
open Set
open scoped BigOperators
namespace PoincareMT.nD.aDt
variable {X : Type*} [Qb X] {K : Set X} {n : ℕ}
theorem puM {P : X → Gamma n} (hP : Qc P K) :
    Qc (fun p => fVI n (P p)) K := by
  have hh (i j k : Fin n) := continuousOn_pi.mp (continuousOn_pi.mp
    (continuousOn_pi.mp hP i) j) k
  apply continuousOn_pi.mpr
  intro i
  apply continuousOn_pi.mpr
  intro j
  apply continuousOn_pi.mpr
  intro k
  exact ((hh i j k).neg.sub (hh j k i)).add (hh k i j)
theorem lOR {I0 : X → Inverse n} {P : X → Gamma n}
    (hI : Qc I0 K) (hP : Qc P K) :
    Qc (fun p => ewr (I0 p) (P p)) K := by
  dsimp only [ewr, LinearMap.coe_mk, AddHom.coe_mk]
  let L : (Fin n → Fin n → V n) →L[ℝ] FA n :=
    ContinuousLinearMap.a77
  apply L.continuous.comp_continuousOn
  apply continuousOn_pi.mpr
  intro j
  apply continuousOn_pi.mpr
  intro i
  apply hI.clm_apply
  apply continuousOn_finsetSum
  intro k _
  exact (continuousOn_pi.mp (continuousOn_pi.mp
    (continuousOn_pi.mp hP i) j) k).smul continuousOn_const
theorem wT8 {gamma : X → Gamma n}
    (hg : Qc gamma K) (S : FS n) :
    Qc (fun p => fVw (gamma p) S) K := by
  apply continuousOn_pi.mpr
  intro i
  apply continuousOn_pi.mpr
  intro j
  apply continuousOn_pi.mpr
  intro k
  have hh (a b : Fin n) : Qc
      (fun x => ∑ q : Fin n, gamma x i a q * ∑ l : Fin n, raw S l l q b) K :=
    continuousOn_finsetSum _ (fun q _ => (continuousOn_pi.mp
      (continuousOn_pi.mp (continuousOn_pi.mp hg i) a) q).mul continuousOn_const)
  have hh' : Qc
      (fun x => ∑ q : Fin n, gamma x i k q * ∑ l : Fin n, raw S l l j q) K :=
    continuousOn_finsetSum _ (fun q _ => (continuousOn_pi.mp
      (continuousOn_pi.mp (continuousOn_pi.mp hg i) k) q).mul continuousOn_const)
  exact (hh j k).neg.sub hh'
theorem wT9 {R1 : X → Raw n}
    (hR : Qc R1 K) (A : FA n) :
    Qc (fun p => fVv (R1 p) A) K := by
  have hh (a b : Fin n) : Qc (fun x => ∑ l : Fin n, R1 x l l a b) K :=
    continuousOn_finsetSum _ (fun l _ => continuousOn_pi.mp (continuousOn_pi.mp
      (continuousOn_pi.mp (continuousOn_pi.mp hR l) l) a) b)
  apply continuousOn_pi.mpr
  intro i
  apply continuousOn_pi.mpr
  intro j
  apply continuousOn_pi.mpr
  intro k
  exact (continuousOn_finsetSum _ (fun q _ => (hh q k).const_mul (ag A i j q))).neg.sub
    (continuousOn_finsetSum _ (fun q _ => (hh j q).const_mul (ag A i k q)))
theorem wUa {dS : ℕ}
    (qS : FS n ≃L[ℝ] Qa ℝ (Fin dS)) {I0 : X → Inverse n}
    (hI : Qc I0 K) (d : Fin dS × Fin n → ℝ) :
    Qc (fun p => jPU qS (I0 p) d) K := by
  exact lOR hI continuousOn_const
theorem wUb {I0 : X → Inverse n}
    {vp : X → Fin n → Fin n → V n}
    (hI : Qc I0 K) (hv : Qc vp K) (H : FH n) :
    Qc (fun p => isj (I0 p) (vp p) H) K := by
  dsimp only [isj, LinearMap.coe_mk, AddHom.coe_mk]
  let L : (Fin n → Fin n → V n) →L[ℝ] FA n :=
    ContinuousLinearMap.a77
  apply L.continuous.comp_continuousOn
  apply continuousOn_pi.mpr
  intro j
  apply continuousOn_pi.mpr
  intro i
  exact (hI.clm_apply (H.continuous.comp_continuousOn
    (continuousOn_pi.mp (continuousOn_pi.mp hv i) j))).neg
theorem wUc {I0 : X → Inverse n} {R1 : X → Raw n}
    (hI : Qc I0 K) (hR : Qc R1 K) (A : FA n) :
    Qc (fun p => jPV (I0 p) (R1 p) A) K := by
  exact lOR hI
    (puM (wT9 hR A))
theorem wUd {I0 : X → Inverse n} {gamma : X → Gamma n}
    (hI : Qc I0 K) (hg : Qc gamma K) (S : FS n) :
    Qc (fun p => jPW (I0 p) (gamma p) S) K := by
  exact lOR hI
    (puM (wT8 hg S))
end PoincareMT.nD.aDt
end
section
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.nD
open aDt
theorem wZn
    {g : RiemannianMetric 3 cZ} (e : ahQ g)
    {dH dA dS : ℕ} (qH : FH 3 ≃L[ℝ] EuclideanSpace ℝ (Fin dH))
    (qA : FA 3 ≃L[ℝ] EuclideanSpace ℝ (Fin dA))
    (qS : FS 3 ≃L[ℝ] EuclideanSpace ℝ (Fin dS))
    {K : Set cZ} (hK : IsCompact K) (hKU : K ⊆ aoG e) :
    letI := (aj6 e).isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := (aj6 e).isOpenEmbedding_subtypeVal.isManifold_singleton
      (I := 𝓡 3) (n := ∞)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g0 g1 h0 h1 : RiemannianMetric 3 (aoG e))
      (D0 : aO g0) (D1 : aO g1)
      (E0 : aO h0) (E1 : aO h1)
      (p : aoG e) (r : ℝ), (r = -1 ∨ r = 0 ∨ r = 1) →
      (∀ y ∈ dp8 e r, ∀ u v : TangentSpace (𝓡 3) y,
        g0.inner y u v = h0.inner (bd9 e p r y)
          (mfderiv (𝓡 3) (𝓡 3) (bd9 e p r) y u)
          (mfderiv (𝓡 3) (𝓡 3) (bd9 e p r) y v)) →
      (∀ y ∈ dp8 e r, ∀ u v : TangentSpace (𝓡 3) y,
        g1.inner y u v = h1.inner (bd9 e p r y)
          (mfderiv (𝓡 3) (𝓡 3) (bd9 e p r) y u)
          (mfderiv (𝓡 3) (𝓡 3) (bd9 e p r) y v)) →
      ∀ x : aoG e, (x : cZ) ∈ K →
        amH e r x ∈ K →
        b6O qH qA qS D0 D1 x ≤
          C * b6O qH qA qS E0 E1 (bd9 e p r x) := by
  let := (aj6 e).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := (aj6 e).isOpenEmbedding_subtypeVal.isManifold_singleton
    (I := 𝓡 3) (n := ∞)
  obtain ⟨M, hM, hbounds⟩ := wZp e hK hKU
  obtain ⟨C, hC, acM⟩ := lOU qH qA qS
    (show 0 ≤ M by linarith)
  refine ⟨C, hC, ?_⟩
  intro g0 g1 h0 h1 D0 D1 E0 E1 p r hr hm0 hm1 x hx hshift
  have hrpos : -3 < r := by rcases hr with rfl | rfl | rfl <;> norm_num
  have xQ : x ∈ dp8 e r := hKU hshift
  have hO := wZq e r hrpos
  have hf := wZr e p r hrpos
  have hinv := wY5 e p r hrpos
  let L : V 3 →L[ℝ] V 3 := mfderiv (𝓡 3) (𝓡 3) (amH e r) x
  obtain ⟨hL, hLi⟩ := hbounds r hr x hx
  dsimp only [b6O]
  apply acM L hL (hLi hshift)
  · intro u v
    change g0.inner x u v - g1.inner x u v =
      h0.inner (bd9 e p r x) (L u) (L v) -
        h1.inner (bd9 e p r x) (L u) (L v)
    rw [hm0 x xQ, hm1 x xQ, gFY e p r hrpos x xQ]
    rfl
  · intro u v
    have hi : ∀ᶠ y in 𝓝 x,
        (mfderiv (𝓡 3) (𝓡 3) (bd9 e p r) y).IsInvertible := by
      filter_upwards [hO.mem_nhds xQ] with y hy
      exact hinv y hy
    have wZs : ∀ᶠ y in 𝓝 x, ∀ a b : TangentSpace (𝓡 3) y,
        g0.inner y a b = h0.inner (bd9 e p r y)
          (mfderiv (𝓡 3) (𝓡 3) (bd9 e p r) y a)
          (mfderiv (𝓡 3) (𝓡 3) (bd9 e p r) y b) := by
      filter_upwards [hO.mem_nhds xQ] with y hy
      exact hm0 y hy
    have wZt : ∀ᶠ y in 𝓝 x, ∀ a b : TangentSpace (𝓡 3) y,
        g1.inner y a b = h1.inner (bd9 e p r y)
          (mfderiv (𝓡 3) (𝓡 3) (bd9 e p r) y a)
          (mfderiv (𝓡 3) (𝓡 3) (bd9 e p r) y b) := by
      filter_upwards [hO.mem_nhds xQ] with y hy
      exact hm1 y hy
    have hh := aO.ptM D0 D1 E0 E1
      ((hf x xQ).contMDiffAt (hO.mem_nhds xQ)) hi wZs wZt u v
    erw [gFY e p r hrpos x xQ] at hh
    exact hh
  · intro u v w
    change bcE D0 x u v w - bcE D1 x u v w =
      L.inverse (bcE E0 (bd9 e p r x) (L u) (L v) (L w) -
        bcE E1 (bd9 e p r x) (L u) (L v) (L w))
    rw [map_sub]
    simp only [cuT]
    rw [D0.lN9 E0 hO hf hm0 xQ (hinv x xQ),
      D1.lN9 E1 hO hf hm1 xQ (hinv x xQ),
      gFY e p r hrpos x xQ]
    rfl
end PoincareMT.nD
end
section
set_option maxSynthPendingDepth 16
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.rH
open aaI
local notation "E" => EuclideanSpace ℝ (Fin 3)
noncomputable local instance afaT :
    Qi (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afaU :
    Qn ℝ (aaT 3) := ContinuousLinearMap.toNormedSpace
noncomputable local instance afaV :
    Qi (afh 3) := Prod.normedAddCommGroup
noncomputable local instance afaW :
    Qn ℝ (afh 3) := Prod.normedSpace
noncomputable def bAU (u v : E) (J : afh 3) : ℝ :=
  J.1 u u * J.1 v v - (J.1 u v) ^ 2
noncomputable def gE4 (C : ℝ) (u v : E) (J : afh 3) : ℝ :=
  C⁻¹ * aFc J - aY3 J u v u v / bAU u v J
def bk6 (C : ℝ) (u v : E) : Set (afh 3) :=
  {J | J.1.IsInvertible ∧ 0 < bAU u v J ∧ 0 < gE4 C u v J}
theorem iqS (u v : E) : Qj (bAU u v) := by
  unfold bAU
  fun_prop
theorem wJP (C : ℝ) (u v : E) {J : afh 3}
    (hJ : J.1.IsInvertible) (acN : bAU u v J ≠ 0) :
    ContinuousAt (gE4 C u v) J :=
  (continuousAt_const.mul (ctD hJ).continuousAt).sub
    ((d8l hJ u v u v).continuousAt.div
      (iqS u v).continuousAt acN)
theorem lMg (C : ℝ) (u v : E) : IsOpen (bk6 C u v) := by
  rw [isOpen_iff_mem_nhds]
  intro J hJ
  have hinv := (ebl 3).mem_nhds hJ.1
  have acN := (iqS u v).continuousAt.eventually
    (lt_mem_nhds hJ.2.1)
  have aby := (wJP C u v hJ.1 hJ.2.1.ne').eventually
    (lt_mem_nhds hJ.2.2)
  filter_upwards [hinv, acN, aby] with J' hI hG hM
  exact ⟨hI, hG, hM⟩
set_option synthInstance.maxHeartbeats 400000 in
theorem jOx (C : ℝ) (u v : E)
    {K : Set (afh 3)} (hK : Qr K) (hsub : K ⊆ bk6 C u v) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ J ∈ K, ∀ J' : afh 3,
      ‖J' - J‖ ≤ delta → J' ∈ bk6 C u v := by
  obtain ⟨delta, hdelta, lU⟩ :=
    hK.exists_cthickening_subset_open (lMg C u v) hsub
  refine ⟨delta, hdelta, ?_⟩
  intro J hJ J' iJ
  apply lU
  exact Metric.mem_cthickening_of_dist_le J' J delta K hJ (by
    simpa only [dist_eq_norm] using iJ)
theorem wJQ
    {g : RiemannianMetric 3 E} (D : aO g) (x : E) (C : ℝ) (u v : E)
    (hJ : aax g.jd x ∈ bk6 C u v) :
    ∃ p q : Qf (𝓡 3) x, aO.afl g x p q ∧
      D.oH x p q < C⁻¹ * D.aF x := by
  let : Bundle.RiemannianBundle (Qf (𝓡 3) : E → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have acN : 0 < g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2 := hJ.2.1
  obtain ⟨p, q, hp, hq, hpq, hvalue⟩ :=
    jNV (M13.crx D x)
      (fun a b c d => D.awa x a b c d)
      (fun a b c d => D.ayW x a b c d) u v acN
  change g.inner x p p = 1 at hp
  change g.inner x q q = 1 at hq
  change g.inner x p q = 0 at hpq
  change D.jW x p q p q = D.oH x u v at hvalue
  have aby : D.oH x u v < C⁻¹ * D.aF x := by
    have h := hJ.2.2
    simp only [gE4, ev9 D,
      dBT D] at h
    exact sub_pos.mp h
  refine ⟨p, q, ⟨hp, hq, hpq⟩, ?_⟩
  calc
    D.oH x p q = D.jW x p q p q := by
      simp only [aO.oH, hp, hq, hpq, one_mul,
        zero_pow (by decide : 2 ≠ 0), sub_zero, div_one]
    _ = D.oH x u v := hvalue
    _ < C⁻¹ * D.aF x := aby
set_option synthInstance.maxHeartbeats 400000 in
theorem pqz (C : ℝ) (u v : E)
    {K : Set (afh 3)} (hK : Qr K) (hsub : K ⊆ bk6 C u v)
    {L : ℝ} (hL : 0 ≤ L) :
    ∃ delta tau : ℝ, 0 < delta ∧ 0 < tau ∧
      ∀ (B : ℝ → E → aaT 3) (x : E) (J : afh 3), J ∈ K →
      ‖aax (B 0) x - J‖ ≤ delta →
      ∀ t : ℝ, 0 ≤ t → t ≤ tau →
      (∀ j ≤ 2, ‖iteratedFDeriv ℝ j (B t) x - iteratedFDeriv ℝ j (B 0) x‖ ≤ L * t) →
        aax (B t) x ∈ bk6 C u v := by
  obtain ⟨d, hd, aby⟩ := jOx C u v hK hsub
  let tau := (d / 3) / (L + 1)
  have hden : 0 < L + 1 := by linarith only [hL]
  have kB : 0 < tau := div_pos (by positivity) hden
  have hLt : L * tau ≤ d / 3 := by
    calc
      _ ≤ (L + 1) * tau := mul_le_mul_of_nonneg_right (by linarith) kB.le
      _ = d / 3 := by dsimp [tau]; field_simp
  refine ⟨d / 3, tau, by positivity, kB, ?_⟩
  intro B x J hJ z5 t _ht htime qO
  apply aby J hJ _
  calc
    _ ≤ ‖aax (B t) x - aax (B 0) x‖ +
        ‖aax (B 0) x - J‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ L * t + d / 3 := add_le_add (flf _ _ _ qO) z5
    _ ≤ L * tau + d / 3 := add_le_add (mul_le_mul_of_nonneg_left htime hL) le_rfl
    _ ≤ d := by linarith only [hLt, hd]
end PoincareMT.rH
end
section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.rH
theorem wKy
    (n m : ℕ) (K : ℕ → ℝ) (hK : ∀ j, 0 ≤ K j)
    {a b Z H : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hZ : 1 ≤ Z) (hH : 0 ≤ H) :
    ∃ B L : ℝ, 1 ≤ B ∧ 0 ≤ L ∧
      ∀ {M : Type*} [Qb M]
        [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M] [T2Space M]
        {l r : ℝ} (_hlr : l < r) (F : bY n M (Icc l r)), r - l ≤ H →
        ∀ {U : Set (Qa ℝ (Fin n))}, IsOpen U →
        ∀ {e : Qa ℝ (Fin n) → M}, Qg (𝓡 n) (𝓡 n) ∞ e U →
        (∀ y ∈ U, (mfderiv (𝓡 n) (𝓡 n) e y).IsInvertible) →
        (∀ t ∈ Icc l r, ∀ x ∈ U, ∀ v,
          a * ‖v‖ ^ 2 ≤ (F.metric t).c7 e x v v) →
        (∀ t ∈ Icc l r, ∀ x ∈ U, ∀ v,
          (F.metric t).c7 e x v v ≤ b * ‖v‖ ^ 2) →
        (∀ t ∈ Icc l r, ∀ x ∈ U, ∀ j ≤ m,
          (F.connection t).aah j (e x) ≤ K j) →
        (∀ x ∈ U, ∀ j ≤ m,
          ‖iteratedFDeriv ℝ j ((F.metric l).c7 e) x‖ ≤ Z) →
        ∀ j ≤ m, ∀ x ∈ U,
          (∀ t ∈ Icc l r,
            ‖iteratedFDeriv ℝ j ((F.metric t).c7 e) x‖ ≤ B) ∧
          (∀ s ∈ Icc l r, ∀ t ∈ Icc l r,
            ‖iteratedFDeriv ℝ j ((F.metric t).c7 e) x -
              iteratedFDeriv ℝ j ((F.metric s).c7 e) x‖ ≤ L * |t - s|) := by
  induction m with
  | zero =>
      have hK0 := hK 0
      refine ⟨max b 1, 2 * (n : ℝ) ^ 3 * K 0 * b, le_max_right _ _,
        by positivity, ?_⟩
      intro M _ _ _ _ l r hlr F _ U hU e he _ _ j4 kq _ j hj x hx
      obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
      have hc : ∀ t ∈ Icc l r, ∀ y ∈ U,
          (F.connection t).iQ (e y) ≤ K 0 := by
        intro t ht y hy
        simpa only [aO.aXU] using kq t ht y hy 0 le_rfl
      obtain ⟨hnorm, htime⟩ := pqK hlr hb (hK 0) F hU he
        j4 hc x hx
      exact ⟨fun t ht => (hnorm t ht).trans (le_max_left _ _), htime⟩
  | succ q ih =>
      obtain ⟨B₀, L₀, hB₀, hL₀, b4o⟩ := ih
      obtain ⟨B₁, L₁, hB₁, hL₁, hnext⟩ :=
        wKz n q K hK ha hb hB₀ hZ hH
      refine ⟨max B₀ B₁, max L₀ L₁, hB₀.trans (le_max_left _ _),
        hL₀.trans (le_max_left _ _), ?_⟩
      intro M _ _ _ _ l r hlr F htime U hU e he hi jG j4 kq z5
      have nW := b4o hlr F htime hU he hi jG j4
        (fun t ht x hx j hj => kq t ht x hx j (by omega))
        (fun x hx j hj => z5 x hx j (by omega))
      have tW := hnext hlr F htime hU he hi jG j4 kq
        (fun t ht x hx j _ hj => (nW j hj x hx).1 t ht)
        (fun x hx => z5 x hx (q + 1) le_rfl)
      intro j hj x hx
      by_cases heq : j = q + 1
      · subst j
        obtain ⟨hnorm, hmod⟩ := tW x hx
        refine ⟨fun t ht => (hnorm t ht).trans (le_max_right _ _), ?_⟩
        intro s hs t ht
        exact (hmod s hs t ht).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
      · obtain ⟨hnorm, hmod⟩ := nW j (by omega) x hx
        refine ⟨fun t ht => (hnorm t ht).trans (le_max_left _ _), ?_⟩
        intro s hs t ht
        exact (hmod s hs t ht).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
end PoincareMT.rH
end
section
set_option maxSynthPendingDepth 12
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.rH
open aaI aaI.Bootstrap
theorem lMM
    {alpha : Type*} (l : Filter alpha) (n : ℕ)
    (f : alpha → ℝ × Qa ℝ (Fin n) → aaT n)
    (J : alpha → Set ℝ) (U : alpha → Set (Qa ℝ (Fin n)))
    (S : alpha → Set (ℝ × Qa ℝ (Fin n)))
    (hsmooth : ∀ k, Qu ℝ ∞ (f k) (J k ×ˢ U k))
    (hJ : ∀ k, IsOpen (J k)) (hU : ∀ k, IsOpen (U k))
    (hS : ∀ k, S k ⊆ J k ×ˢ U k)
    (bEO : ∀ k p, p ∈ J k ×ˢ U k → (f k p).IsInvertible)
    (ay2 : ∀ k t, t ∈ J k → ∀ x ∈ U k,
      HasDerivAt (fun s => f k (s, x))
        (a5C n (aax (fun y => f k (t, y)) x)) t)
    {a : ℝ} (ha : 0 < a)
    (aBS : ∀ᶠ k in l, ∀ p ∈ S k, ∀ v,
      a * ‖v‖ ^ 2 ≤ f k p v v)
    (ag1 : ∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k in l,
      ∀ p ∈ S k, ∀ j ≤ m,
        ‖iteratedFDeriv ℝ j (fun x => f k (p.1, x)) p.2‖ ≤ B) :
    ∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k in l,
      ∀ p ∈ S k, ‖iteratedFDeriv ℝ m (f k) p‖ ≤ B := by
  apply eqP l
    (bAv n) (bIO n)
    f J U S hsmooth hJ hU hS
  · intro k p hp
    change ((aEy n (ah6 2 (f k) p)).1).IsInvertible
    rw [aRi]
    exact bEO k p hp
  · intro k p hp
    rw [a0J, Function.comp_apply, aRi]
    exact (ay2 k p.1 hp.1 p.2 hp.2).deriv
  · intro j
    obtain ⟨B, hB, hbound⟩ := ag1 j
    exact ⟨B, hB, hbound.mono fun k hk p hp => hk p hp j le_rfl⟩
  · intro j
    obtain ⟨B, hB, hbound⟩ := ag1 (2 + j)
    obtain ⟨K, hK, hKU, agg⟩ := da7 n j ha B
    refine ⟨K, hK, hKU, ?_⟩
    filter_upwards [hbound, aBS] with k hk hell p hp
    apply agg
    · exact (pi_norm_le_iff_of_nonneg hB).mpr (fun d => hk p hp d (by omega))
    · exact hell p hp
end PoincareMT.rH
end
section
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.rH
open aaI aaI.Bootstrap
theorem pqZ
    {n : ℕ} {J S : Set ℝ} {U : Set (Qa ℝ (Fin n))}
    (hJ : IsOpen J) (hU : IsOpen U) (hS : S.Finite)
    {B : ℝ × Qa ℝ (Fin n) → aaT n}
    (hsmooth : Qu ℝ ∞ B ((J \ S) ×ˢ U))
    (oD : ∀ t ∈ J, Qu ℝ ∞ (fun x => B (t, x)) U)
    (qO : ∀ m : ℕ, Qc
      (fun p => iteratedFDeriv ℝ m (fun x => B (p.1, x)) p.2) (J ×ˢ U))
    (hinv : ∀ p ∈ J ×ˢ U, (B p).IsInvertible)
    (aoC : ∀ t ∈ J, t ∉ S → ∀ x ∈ U,
      HasDerivAt (fun s => B (s, x))
        (a5C n (aax (fun y => B (t, y)) x)) t) :
    Qu ℝ ∞ B (J ×ˢ U) := by
  apply wGJ hJ hU hS
    (bAv n) (bIO n)
    hsmooth oD qO
  · intro p hp
    change (aEy n (ah6 2 B p)).1.IsInvertible
    rw [aRi]
    exact hinv p hp
  · intro t ht hnot x hx
    simpa only [a0J, Function.comp_apply, aRi]
      using aoC t ht hnot x hx
set_option maxHeartbeats 800000 in
theorem pq1
    {n : ℕ} {J S : Set ℝ} {U : Set (Qa ℝ (Fin n))}
    (hJ : IsOpen J) (hS : S.Finite)
    {B : ℝ × Qa ℝ (Fin n) → aaT n}
    (hB : Qc B (J ×ˢ U))
    (qO : ∀ m : ℕ, Qc
      (fun p => iteratedFDeriv ℝ m (fun x => B (p.1, x)) p.2) (J ×ˢ U))
    (hinv : ∀ p ∈ J ×ˢ U, (B p).IsInvertible)
    (aoC : ∀ t ∈ J, t ∉ S → ∀ x ∈ U,
      HasDerivAt (fun s => B (s, x))
        (a5C n (aax (fun y => B (t, y)) x)) t)
    {t : ℝ} (ht : t ∈ J) {x : Qa ℝ (Fin n)} (hx : x ∈ U) :
    HasDerivAt (fun s => B (s, x))
      (a5C n (aax (fun y => B (t, y)) x)) t := by
  have nQ : Qc (ah6 2 B) (J ×ˢ U) :=
    continuousOn_pi.mpr fun m => qO m.1
  have hQ : Qc (fun p => a0J n (ah6 2 B p))
      (J ×ˢ U) := by
    apply (bIO n).continuousOn.comp nQ
    intro p hp
    change (aEy n (ah6 2 B p)).1.IsInvertible
    rw [aRi]
    exact hinv p hp
  have htime := hQ.comp (continuousOn_id.prodMk continuousOn_const)
    (fun _ hs => ⟨hs, hx⟩)
  simp only [a0J, Function.comp_apply, aRi] at htime
  exact Poincare.poY hJ hS
    (hB.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hs => ⟨hs, hx⟩))
    htime (fun s hs hnot => aoC s hs hnot x hx) ht
theorem eTM
    {n : ℕ} {M : Type*} [Qb M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    {J : Set ℝ} (F : bY n M J) (hJ : IsOpen J)
    {U : Set (Qa ℝ (Fin n))} (hU : IsOpen U)
    {e : Qa ℝ (Fin n) → M} (he : Qg (𝓡 n) (𝓡 n) ∞ e U)
    (hi : ∀ x ∈ U, (mfderiv (𝓡 n) (𝓡 n) e x).IsInvertible)
    {t : ℝ} (ht : t ∈ J) {x : Qa ℝ (Fin n)} (hx : x ∈ U) :
    HasDerivAt (fun s => (F.metric s).c7 e x)
      (a5C n (aax ((F.metric t).c7 e) x)) t := by
  rw [← dRe F hJ hU he hi ht hx]
  have hd : Qs ℝ (fun s => (F.metric s).c7 e x) t :=
    F.gFc hJ hU he ht hx
  exact hd.hasDerivAt
end PoincareMT.rH
end
section
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.rH
open aaI
local notation "E" => EuclideanSpace ℝ (Fin 3)
noncomputable local instance ae9D :
    Qi (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance ae9E :
    Qn ℝ (aaT 3) := ContinuousLinearMap.toNormedSpace
noncomputable local instance ae9F :
    Qi (afh 3) := Prod.normedAddCommGroup
noncomputable local instance ae9G :
    Qn ℝ (afh 3) := Prod.normedSpace
theorem lLS
    {A B : l5.{u}}
    {g : ℝ → RiemannianMetric 3 A.carrier} {gT : RiemannianMetric 3 B.carrier}
    {f : A.carrier → B.carrier} {V : Set A.carrier} {T : ℝ}
    (hlim : a6T A B g gT f V T)
    (q : A.carrier) (hq : q ∈ V) {U : Set E} (hU : IsOpen U)
    (lC : U ⊆ (extChartAt (𝓡 3) q).target)
    (hV : (extChartAt (𝓡 3) q).symm '' U ⊆ V)
    (hf : Qg (𝓡 3) (𝓡 3) ∞ (f ∘ (extChartAt (𝓡 3) q).symm) U)
    {x : E} (hx : x ∈ U) :
    Tendsto (fun t => aax
      ((g t).c7 (extChartAt (𝓡 3) q).symm) x) (𝓝[<] T)
      (𝓝 (aax (gT.c7
        (f ∘ (extChartAt (𝓡 3) q).symm)) x)) := by
  apply Metric.tendsto_nhds.mpr
  intro eta jh
  have hj (j : ℕ) : ∀ᶠ t in 𝓝[<] T,
      ‖iteratedFDeriv ℝ j ((g t).c7 (extChartAt (𝓡 3) q).symm) x -
        iteratedFDeriv ℝ j (gT.c7
          (f ∘ (extChartAt (𝓡 3) q).symm)) x‖ ≤ eta / 2 := by
    obtain ⟨d, hd, hbound⟩ := lLW hlim q hq hU
      lC hV hf j (isCompact_singleton (x := x)) (singleton_subset_iff.mpr hx)
      (half_pos jh)
    filter_upwards [Ioo_mem_nhdsLT (by linarith : T - d < T)] with t ht
    exact (hbound t ht.1 ht.2 x (mem_singleton x)).le
  filter_upwards [hj 0, hj 1, hj 2] with t h0 h1 h2
  rw [dist_eq_norm]
  apply (flf _ _ x ?_).trans_lt (half_lt_self jh)
  intro j hj
  interval_cases j <;> assumption
end PoincareMT.rH
end
section
set_option maxSynthPendingDepth 16
open Set
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.rH
open PoincareMT.aaI
local notation "E" n:max => EuclideanSpace ℝ (Fin n)
noncomputable local instance ae8R (n : ℕ) :
    Qi (aaT n) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance ae8S (n : ℕ) :
    Qn ℝ (aaT n) := ContinuousLinearMap.toNormedSpace
noncomputable local instance ae8T (n : ℕ) :
    Qi (afh n) := Prod.normedAddCommGroup
noncomputable local instance ae8U (n : ℕ) :
    Qn ℝ (afh n) := Prod.normedSpace
noncomputable local instance ae8V (n : ℕ) :
    Qi (Fin n → afh n) := Pi.normedAddCommGroup
noncomputable local instance ae8W (n : ℕ) :
    Qn ℝ (Fin n → afh n) := Pi.normedSpace
noncomputable local instance ae8X (n : ℕ) :
    Qi (byL n) := Prod.normedAddCommGroup
noncomputable local instance ae8Y (n : ℕ) :
    Qn ℝ (byL n) := Prod.normedSpace
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
theorem wHk
    (n : ℕ) {a : ℝ} (ha : 0 < a) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : RiemannianMetric n (E n))
      (D : aO g) (x : E n),
      ‖a6Y g.jd x‖ ≤ B →
      (∀ v : E n, a * ‖v‖ ^ 2 ≤ g.inner x v v) →
        |D.laplacian D.aF x + 2 * D.z6 x| ≤ C := by
  let : FiniteDimensional ℝ (aaT n) := by infer_instance
  let : FiniteDimensional ℝ (E n →L[ℝ] aaT n) := by infer_instance
  let : FiniteDimensional ℝ (E n →L[ℝ] E n →L[ℝ] aaT n) := by infer_instance
  let : FiniteDimensional ℝ (afh n) := by infer_instance
  let : FiniteDimensional ℝ (Fin n → afh n) := by infer_instance
  let : FiniteDimensional ℝ (Fin n → Fin n → afh n) := by infer_instance
  let : FiniteDimensional ℝ (byL n) := by infer_instance
  let : ProperSpace (byL n) :=
    FiniteDimensional.proper ℝ (byL n)
  let K : Set (byL n) :=
    {J | ‖J‖ ≤ B ∧ ∀ v : E n, a * ‖v‖ ^ 2 ≤ J.1.1 v v}
  have hK : Qr K := by
    apply Metric.isCompact_iff_isClosed_bounded.mpr
    constructor
    · apply (isClosed_le continuous_norm continuous_const).inter
      change IsClosed {J : byL n | ∀ v : E n, a * ‖v‖ ^ 2 ≤ J.1.1 v v}
      rw [Set.ofPred_forall]
      apply isClosed_iInter
      intro v
      exact isClosed_le continuous_const
        ((continuous_fst.fst.clm_apply continuous_const).clm_apply continuous_const)
    · exact isBounded_iff_forall_norm_le.mpr ⟨B, fun _ hJ => hJ.1⟩
  let f (J : byL n) : ℝ :=
    |eTC J| + 2 * (n : ℝ) ^ 2 * (‖bGa J.1‖ / a) ^ 2
  have hf : Qc f K := by
    intro J hJ
    have hi := aF4.bu6 ha hJ.2
    have hL := (ppk hi).abs
    have hR := ((fUH hi).continuousAt.comp continuousAt_fst).norm
    exact (hL.add (((hR.div_const a).pow 2).const_mul (2 * (n : ℝ) ^ 2))).continuousWithinAt
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro g D x hnorm hell
  have asQ : 0 ≤ D.z6 x :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hbound := wHl D x ha hell
  calc
    _ ≤ |D.laplacian D.aF x| + |2 * D.z6 x| := abs_add_le _ _
    _ = |D.laplacian D.aF x| + 2 * D.z6 x := by
      rw [abs_of_nonneg (mul_nonneg (by norm_num) asQ)]
    _ ≤ |D.laplacian D.aF x| +
        2 * (n : ℝ) ^ 2 * (‖bGa
          (aax g.jd x)‖ / a) ^ 2 := by linarith
    _ = f (a6Y g.jd x) := by
      dsimp [f]
      rw [ppl D]
      rfl
    _ ≤ ‖f (a6Y g.jd x)‖ := le_abs_self _
    _ ≤ C := hC _ ⟨hnorm, hell⟩
    _ ≤ max C 1 := le_max_left _ _
theorem jN6 {n m : ℕ}
    {B : E n → aaT n} {x : E n} (hB : Qm ℝ ∞ B x)
    {C : ℝ} (hbound : ∀ j ≤ m + 2, ‖iteratedFDeriv ℝ j B x‖ ≤ C) :
    ‖iteratedFDeriv ℝ m (aax B) x‖ ≤ C := by
  have hB' := hB.fderiv_right (m := ∞) (by simp)
  have hB'' := hB'.fderiv_right (m := ∞) (by simp)
  change ‖iteratedFDeriv ℝ m (fun y => (B y, fderiv ℝ B y,
    fderiv ℝ (fderiv ℝ B) y)) x‖ ≤ C
  rw [iteratedFDeriv_prodMk hB (hB'.prodMk hB'') (by exact_mod_cast le_top),
    ContinuousMultilinearMap.opNorm_prod]
  apply max_le (hbound m (by omega))
  rw [iteratedFDeriv_prodMk hB' hB'' (by exact_mod_cast le_top),
    ContinuousMultilinearMap.opNorm_prod,
    norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv]
  exact max_le (hbound (m + 1) (by omega)) (hbound (m + 1 + 1) (by omega))
set_option maxHeartbeats 800000 in
theorem lLw {n : ℕ}
    {B : E n → aaT n} {x : E n} (hB : Qm ℝ ∞ B x)
    {C : ℝ} (hbound : ∀ j ≤ 4, ‖iteratedFDeriv ℝ j B x‖ ≤ C) :
    ‖a6Y B x‖ ≤ C := by
  have hJ (m : ℕ) (hm : m ≤ 2) : ‖iteratedFDeriv ℝ m (aax B) x‖ ≤ C :=
    jN6 hB (fun j hj => hbound j (by omega))
  have hzero := hJ 0 (by omega)
  have hone := hJ 1 (by omega)
  have htwo := hJ 2 le_rfl
  rw [norm_iteratedFDeriv_zero] at hzero
  rw [norm_iteratedFDeriv_one] at hone
  have kJ : ‖fderiv ℝ (fderiv ℝ (aax B)) x‖ =
      ‖iteratedFDeriv ℝ 2 (aax B) x‖ := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
  exact wGI (EuclideanSpace.basisFun (Fin n) ℝ)
    (fun i => (EuclideanSpace.basisFun (Fin n) ℝ).norm_eq_one i |>.le)
    _ _ _ hzero hone (kJ.le.trans htwo)
theorem jN3
    (n : ℕ) {a : ℝ} (ha : 0 < a) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : RiemannianMetric n (E n))
      (D : aO g) (x : E n),
      (∀ j ≤ 4, ‖iteratedFDeriv ℝ j g.jd x‖ ≤ B) →
      (∀ v : E n, a * ‖v‖ ^ 2 ≤ g.inner x v v) →
        |D.laplacian D.aF x + 2 * D.z6 x| ≤ C := by
  obtain ⟨C, hC, hbound⟩ := wHk n ha B
  refine ⟨C, hC, ?_⟩
  intro g D x qO hell
  exact hbound g D x
    (lLw (g.afL x) qO) hell
end PoincareMT.rH
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.rH
variable {n : ℕ} {M N : Type*}
  [Qb M] [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M] [T2Space M]
  [Qb N] [Qd (Qa ℝ (Fin n)) N]
  [Qe (𝓡 n) ∞ N] [T2Space N]
  {g : RiemannianMetric n M} {h : RiemannianMetric n N}
theorem iqG
    (D : aO g) (D' : aO h) {f : M → N} {U : Set M}
    (hU : IsOpen U) (hf : Qg (𝓡 n) (𝓡 n) ∞ f U)
    (hinv : ∀ y ∈ U, (mfderiv (𝓡 n) (𝓡 n) f y).IsInvertible)
    (d7 : ∀ y ∈ U, ∀ v w : Qf (𝓡 n) y, g.inner y v w =
      h.inner (f y) (mfderiv (𝓡 n) (𝓡 n) f y v) (mfderiv (𝓡 n) (𝓡 n) f y w))
    {x : M} (hx : x ∈ U) :
    D'.aF (f x) = D.aF x ∧
      D'.z6 (f x) = D.z6 x := by
  obtain ⟨L, hL⟩ := hinv x hx
  apply (ppm D D' x (f x) L.toLinearEquiv
    (fun v w => ?_) (fun v w a b => ?_)).2
  · rw [d7 x hx, ← hL]
    rfl
  · rw [D.bdj D' hU hf d7 hx, ← hL]
    rfl
theorem wHm
    (D : aO g) (D' : aO h) {f : M → N} {U : Set M}
    (hU : IsOpen U) (hf : Qg (𝓡 n) (𝓡 n) ∞ f U)
    (hinv : ∀ y ∈ U, (mfderiv (𝓡 n) (𝓡 n) f y).IsInvertible)
    (d7 : ∀ y ∈ U, ∀ v w : Qf (𝓡 n) y, g.inner y v w =
      h.inner (f y) (mfderiv (𝓡 n) (𝓡 n) f y v) (mfderiv (𝓡 n) (𝓡 n) f y w))
    {x : M} (hx : x ∈ U)
    (hscalar : Qo (𝓡 n) 𝓘(ℝ, ℝ) ∞ D'.aF (f x)) :
    D.laplacian D.aF x + 2 * D.z6 x =
      D'.laplacian D'.aF (f x) + 2 * D'.z6 (f x) := by
  have hid := fun y hy => iqG D D' hU hf hinv d7
    (x := y) hy
  have heq : D.aF =ᶠ[𝓝 x] D'.aF ∘ f := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (hid y hy).1.symm
  rw [D.aUf heq,
    D.b89 D' (hf.contMDiffAt (hU.mem_nhds hx))
      (eventually_of_mem (hU.mem_nhds hx) (fun y hy => hinv y hy))
      (eventually_of_mem (hU.mem_nhds hx) (fun y hy => d7 y hy)) hscalar,
    (hid x hx).2]
theorem lLy
    (D : aO g) (D' : aO h) {f : M → N} {U : Set M}
    (hU : IsOpen U) (hf : Qg (𝓡 n) (𝓡 n) ∞ f U)
    (hinv : ∀ y ∈ U, (mfderiv (𝓡 n) (𝓡 n) f y).IsInvertible)
    {Q : ℝ} (hQ : 0 < Q)
    (d7 : ∀ y ∈ U, ∀ v w : Qf (𝓡 n) y,
      h.inner (f y) (mfderiv (𝓡 n) (𝓡 n) f y v) (mfderiv (𝓡 n) (𝓡 n) f y w) =
        Q * g.inner y v w) {x : M} (hx : x ∈ U) :
    D'.aF (f x) = D.aF x / Q := by
  let DQ := byK g D Q hQ
  have hm (y : M) (hy : y ∈ U) (v w : Qf (𝓡 n) y) :
      (aEY g Q hQ).inner y v w =
        h.inner (f y) (mfderiv (𝓡 n) (𝓡 n) f y v) (mfderiv (𝓡 n) (𝓡 n) f y w) :=
    (dpM g Q hQ y v w).trans (d7 y hy v w).symm
  rw [(iqG DQ D' hU hf hinv hm hx).1]
  exact M13.bgV g (aEY g Q hQ)
    (Diffeomorph.refl (𝓡 n) M ∞) Q hQ (c2z hQ) D DQ x
theorem wHn
    (D : aO g) (D' : aO h) {f : M → N} {U : Set M}
    (hU : IsOpen U) (hf : Qg (𝓡 n) (𝓡 n) ∞ f U)
    (hinv : ∀ y ∈ U, (mfderiv (𝓡 n) (𝓡 n) f y).IsInvertible)
    {Q : ℝ} (hQ : 0 < Q)
    (d7 : ∀ y ∈ U, ∀ v w : Qf (𝓡 n) y,
      h.inner (f y) (mfderiv (𝓡 n) (𝓡 n) f y v) (mfderiv (𝓡 n) (𝓡 n) f y w) =
        Q * g.inner y v w) {x : M} (hx : x ∈ U)
    (hscalar : Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ D.aF)
    (bFM : Qo (𝓡 n) 𝓘(ℝ, ℝ) ∞ D'.aF (f x)) :
    D'.laplacian D'.aF (f x) + 2 * D'.z6 (f x) =
      (D.laplacian D.aF x + 2 * D.z6 x) / Q ^ 2 := by
  let DQ := byK g D Q hQ
  have hm (y : M) (hy : y ∈ U) (v w : Qf (𝓡 n) y) :
      (aEY g Q hQ).inner y v w =
        h.inner (f y) (mfderiv (𝓡 n) (𝓡 n) f y v) (mfderiv (𝓡 n) (𝓡 n) f y w) :=
    (dpM g Q hQ y v w).trans (d7 y hy v w).symm
  rw [← wHm DQ D' hU hf hinv hm hx bFM]
  exact jN4 D hQ x hscalar
end PoincareMT.rH
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.rH
theorem wHd
    {n : ℕ} {M N : Type*} [Qb M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M] [T2Space M]
    [Qb N] [Qd (Qa ℝ (Fin n)) N]
    [Qe (𝓡 n) ∞ N] [T2Space N]
    {g : RiemannianMetric n M} {h : RiemannianMetric n N}
    (D : aO g) (D' : aO h)
    (f : Diffeomorph (𝓡 n) (𝓡 n) M N ∞) (hf : ame g h f 1)
    (hscalar : Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ D'.aF) (x : M) :
    D.laplacian D.aF x + 2 * D.z6 x =
      D'.laplacian D'.aF (f x) + 2 * D'.z6 (f x) := by
  have hS : D.aF = D'.aF ∘ f := by
    funext y
    symm
    simpa only [div_one, Function.comp_apply] using
      M13.bgV g h f 1 zero_lt_one hf D D' y
  have hR : D'.z6 (f x) = D.z6 x := by
    simpa only [one_pow, div_one] using
      ppj g h f 1 zero_lt_one hf D D' x
  rw [hS, D.b89 D' f.contMDiffAt
    (Eventually.of_forall fun y => M13.dNE f y)
    (Eventually.of_forall fun y v w => by simpa only [one_mul] using (hf y v w).symm)
    (hscalar (f x)), hR]
theorem ebh (F : kW.{u})
    {a b : ℝ} (S : az4 F.slice F.metric a b) (t : Icc a b) :
    ame (S.flow.metric t.1) (F.metric t.1) (S.identify t) 1 := by
  intro x v w
  simpa only [one_mul] using S.amg t x v w
theorem lLu (F : kW.{u})
    {a b : ℝ} (S : az4 F.slice F.metric a b)
    (t : Icc a b) (x : (F.slice a).carrier) :
    (F.connection t.1).aF (S.identify t x) =
      (S.flow.connection t.1).aF x := by
  simpa only [div_one] using M13.bgV
    (S.flow.metric t.1) (F.metric t.1) (S.identify t) 1 zero_lt_one
    (ebh F S t) (S.flow.connection t.1) (F.connection t.1) x
theorem wHe (P : aqZ.{u})
    (F : kW.{u}) {a b : ℝ} (S : az4 F.slice F.metric a b)
    (t : Icc a b) (x : (F.slice a).carrier) :
    (S.flow.connection t.1).laplacian (S.flow.connection t.1).aF x +
        2 * (S.flow.connection t.1).z6 x =
      (F.connection t.1).laplacian (F.connection t.1).aF (S.identify t x) +
        2 * (F.connection t.1).z6 (S.identify t x) :=
  wHd (S.flow.connection t.1) (F.connection t.1)
    (S.identify t) (ebh F S t)
    (flo P (F.connection t.1)) x
end PoincareMT.rH
end
section
set_option backward.isDefEq.respectTransparency true
set_option autoImplicit true
namespace PoincareMT.M36
export PoincareMT.adY
  (eTE bMn fTd jN8 aVP gDm aw9 dcx cJh dTs amj jN9 dDw bjo aku a9g dpN chv cJg cBP ewa aXp cSY iqJ ebg eTz lLD c2B aqK b1T ahr bXy ebi aTI dcO cuM dcP byM aDs a3j flr asv cmW gEQ lLE gER fTf b19 bv8 iqK jOa iqL eTF cg4 jOb jLa lLv eSA jOc jOd flp dcQ ewb cnk baX cuN dMy dpO fUF b2a cSZ bk7 b6y dEf bPV bXK jOe fTe cJz lLF iqM cnj byE iqN lLG aZW evk iqO acJ bGb cS0 eTG aRr aXq auy dTW gES lLH bPU gET aEe bDh fUL fUM in8 lLI cuO aVm gmu iqP gEU gEV bf2 byJ dcR cht lLJ lLK bmU)
end PoincareMT.M36
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set Poincare.GromovHausdorff
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Qq M]
def toBasedMetricSpace (g : RiemannianMetric n M) (p : M) : axe :=
  ⟨M, g.toMetricSpace, p⟩
theorem tzn
    (g : RiemannianMetric n M) (p : M) (hn : 1 ≤ n)
    {δ R κ : ℝ} (hδ : 0 < δ) (hκ : 0 ≤ κ)
    (hcomplete : mC g) (D : aO g)
    (m5 : ∀ x, ∀ v : Qf (𝓡 n) x,
      -(((n : ℝ) - 1) * κ) * g.inner x v v ≤ D.e4 x v v)
    {m : ℕ} (hm : m ∈ b0p (g.toBasedMetricSpace p).base δ R) :
    m ≤ ⌈akE n κ (3 * max R 1) /
      akE n κ (min (δ / 2) (max R 1) / 2)⌉₊ := by
  classical
  let : MetricSpace M := g.toMetricSpace
  let : ProperSpace M := g.a0j hcomplete
  let : Qp M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let : SecondCountableTopology M := g.secondCountableTopology
  let R' := max R 1
  let δ' := min (δ / 2) R'
  have hR' : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hδ' : 0 < δ' := lt_min (by positivity) hR'
  have hcompact : Qr (closure (g.ball p (5 * R'))) := by
    rw [← g.toMetricSpace_ball]
    exact (isCompact_closedBall p (5 * R')).of_isClosed_subset
      isClosed_closure Metric.closure_ball_subset_closedBall
  obtain ⟨S, _, hcard, _, hcover⟩ :=
    g.gkV p hn hR' hδ' (min_le_right _ _)
      hκ hcompact D (fun x _ => m5 x)
  change Nonempty (hN4 p δ R m) at hm
  obtain ⟨w⟩ := hm
  have iJ (i : Fin m) : ∃ z : S, dist (w.center i) z < δ' := by
    have hi : w.center i ∈ g.ball p R' := by
      rw [← g.toMetricSpace_ball]
      exact Metric.ball_subset_ball (le_max_left _ _) (w.aCc i)
    obtain ⟨z, hzS, hz⟩ := mem_iUnion₂.mp (hcover hi)
    refine ⟨⟨z, hzS⟩, ?_⟩
    rw [← g.toMetricSpace_ball] at hz
    exact hz
  choose f hf using iJ
  have hfinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hsep := w.tzo hδ hne
    have hi := hf i
    have hj := hf j
    rw [← hij] at hj
    have ht := dist_triangle (w.center i) (f i) (w.center j)
    rw [dist_comm (f i : M) (w.center j)] at ht
    have cQ : δ' ≤ δ / 2 := min_le_left _ _
    linarith
  have hmS : m ≤ S.card := by
    simpa using Fintype.card_le_of_injective f hfinj
  exact hmS.trans hcard
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set Function MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace PoincareMT.RiemannianMetric
def bz2 (n : ℕ) (K R v : ℝ) : ℝ :=
  let s := min R (Poincare.ODE.Jacobi.a5b K)
  d4Q n s (cza n K R v (s / 4))
theorem dyU (n : ℕ) (K : ℝ) {R : ℝ} (hR : 0 < R) (v : ℝ) :
    0 < bz2 n K R v :=
  oaB n
    (lt_min hR (Poincare.ODE.Jacobi.eKy K)) _
theorem dOe (n : ℕ) (K : ℝ) {R : ℝ} (hR : 0 < R) (v : ℝ) :
    bz2 n K R v < R :=
  (oaC n
    (lt_min hR (Poincare.ODE.Jacobi.eKy K)) _).trans_le (min_le_left _ _)
variable {n : ℕ} {M : Type*} [Qb M]
  [Qp M] [BorelSpace M] [T2Space M] [SecondCountableTopology M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem oaD
    (g : RiemannianMetric n M) (D : aO g) (p : M)
    {K R v : ℝ} (hn : 1 ≤ n) (hK : 0 ≤ K) (hR : 0 < R) (hv : 0 < v)
    (hcompact : IsCompact (closure (g.ball p (2 * R))))
    (kq : ∀ x ∈ g.ball p (2 * R), D.iQ x ≤ K)
    (hvol : letI : LocallyCompactSpace M :=
        ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
      ENNReal.ofReal v ≤ g.e6 (g.ball p R)) :
    let E := EuclideanSpace ℝ (Fin n)
    let c := extChartAt (𝓡 n) p
    let s := min R (Poincare.ODE.Jacobi.a5b K)
    let ρ := bz2 n K R v
    ∃ L : E ≃L[ℝ] E, ∃ e : E → M,
      (∀ a b, g.c7 c.symm (c p) (L a) (L b) = inner ℝ a b) ∧
      ContMDiffOn (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R) ∧ e 0 = p ∧
      HasFDerivAt (fun w => c (e w)) L.toContinuousLinearMap 0 ∧
      (∀ w ∈ Metric.ball 0 R,
        g.og (fun t : ℝ => e (t • w)) {t : ℝ | t • w ∈ Metric.ball 0 R} ∧
        ∀ t ∈ Icc (0 : ℝ) 1,
          g.cV (e (t • w))
            (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun u : ℝ => e (u • w)) t 1) = ‖w‖ ∧
          g.edist p (e (t • w)) ≤ ENNReal.ofReal ‖w‖ * ENNReal.ofReal t) ∧
      (∀ x ∈ Metric.ball 0 s, Function.Bijective (mfderiv (𝓡 n) (𝓡 n) e x)) ∧
      InjOn e (Metric.closedBall 0 ρ) := by
  let : LocallyCompactSpace M :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  dsimp only
  let s := min R (Poincare.ODE.Jacobi.a5b K)
  let w := cza n K R v (s / 4)
  let N := dlp n s w
  let ρ := d4Q n s w
  have hs : 0 < s := lt_min hR (Poincare.ODE.Jacobi.eKy K)
  have hsR : s ≤ R := min_le_left _ _
  have hsK : s ≤ Poincare.ODE.Jacobi.a5b K := min_le_right _ _
  have bZt : g.ball p R ⊆ g.ball p (2 * R) := by
    intro x hx
    exact hx.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
  have cff : IsCompact (closure (g.ball p R)) :=
    hcompact.of_isClosed_subset isClosed_closure (closure_mono bZt)
  have oaE : g.ball p s ⊆ g.ball p R := by
    intro x hx
    exact hx.trans_le (ENNReal.ofReal_le_ofReal hsR)
  have trX : IsCompact (closure (g.ball p s)) :=
    cff.of_isClosed_subset isClosed_closure (closure_mono oaE)
  obtain ⟨hw, hI7⟩ := g.gqm
    D p hn hK hR hv hcompact kq hvol (s := s / 4) (by linarith) (by linarith)
  obtain ⟨L, e, hL, he, he0, hed, ow, afr, hb, aM0, _, hmaps⟩ :=
    g.oas D p hR hK cff
      (fun x hx => kq x (bZt hx))
  refine ⟨L, e, hL, he, he0, hed, ow, fun x hx => (hb x hx).1, ?_⟩
  change InjOn e (Metric.closedBall 0 ρ)
  by_contra hnot
  obtain ⟨z, hzpos, hzρ, kUu⟩ := aM0 ρ
    (oaB n hs w) (trY n hs w) hnot
  have ap3 := trZ n hzρ
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s ⊆ Metric.ball 0 R :=
    Metric.ball_subset_ball hsR
  have hbij := fun x hx => (hb x hx).1
  have hbounds := fun x hx a => (hb x hx).2 a
  have hes := he.mono hsub
  have oaF (a) (ha : a ∈ Metric.ball 0 s) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :=
    ((ow a (hsub ha)).2 t ht).1
  obtain ⟨y, hy, hyp⟩ := g.tr0 D hs hsK hes
    hbounds (fun x hx a => afr x (hsub hx) a)
    (fun x hx => kq _ (bZt (oaE (hmaps s hs hsR hx))))
    (fun a ha t ht => (oaF a ha t ht).le)
    N (tr3 n s w) ((2 : ℝ) • z)
    (smul_ne_zero (by norm_num) (norm_pos_iff.mp hzpos)) (kUu.trans he0.symm) ap3
  have azd := g.tr4 p hs trX L e hL hes he0 hed
    (fun a ha t ht => (ow a (hsub ha)).1 t (hsub ht)) oaF hbounds
    (r := s / 4) (by linarith) (by linarith) y hy
    (fun i => (hyp i).1.trans he0)
    (fun i => tr5 hs (norm_nonneg _) N ap3
      i.val (by omega) (y i) (hyp i).2)
  have al5 := tr6 n s hw
  exact (not_lt_of_ge azd) (al5.trans_le (mul_le_mul_right hI7 _))
theorem jnz
    (g : RiemannianMetric n M) (D : aO g) (p : M)
    {K R v : ℝ} (hn : 1 ≤ n) (hK : 0 ≤ K) (hR : 0 < R) (hv : 0 < v)
    (hcompact : IsCompact (closure (g.ball p (2 * R))))
    (kq : ∀ x ∈ g.ball p (2 * R), D.iQ x ≤ K)
    (hvol : letI : LocallyCompactSpace M :=
        ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
      ENNReal.ofReal v ≤ g.e6 (g.ball p R)) :
    let ρ := bz2 n K R v
    0 < ρ ∧ ρ < R ∧
    ∃ L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
    ∃ Φ : PartialDiffeomorph (𝓡 n) (𝓡 n) (EuclideanSpace ℝ (Fin n)) M ∞,
      Φ.source = Metric.ball 0 ρ ∧ Φ.target = g.ball p ρ ∧ Φ 0 = p ∧
      (∀ a b, g.c7 (extChartAt (𝓡 n) p).symm
        (extChartAt (𝓡 n) p p) (L a) (L b) = inner ℝ a b) ∧
      HasFDerivAt (fun w => extChartAt (𝓡 n) p (Φ w)) L.toContinuousLinearMap 0 ∧
      (∀ w ∈ Metric.ball 0 R,
        g.og (fun t : ℝ => Φ (t • w))
          {t : ℝ | t • w ∈ Metric.ball 0 R}) ∧
      ∀ w ∈ Metric.ball 0 ρ, g.edist p (Φ w) = ENNReal.ofReal ‖w‖ := by
  let : LocallyCompactSpace M :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  dsimp only
  let ρ := bz2 n K R v
  have hρ : 0 < ρ := dyU n K hR v
  have hρR : ρ < R := dOe n K hR v
  obtain ⟨L, e, hL, he, he0, hed, ow, hbij, hinj⟩ :=
    g.oaD D p hn hK hR hv
      hcompact kq hvol
  have cff : IsCompact (closure (g.ball p R)) :=
    hcompact.of_isClosed_subset isClosed_closure (closure_mono (fun x hx =>
      hx.trans_le (ENNReal.ofReal_le_ofReal (by linarith : R ≤ 2 * R))))
  have hρs : ρ < min R (Poincare.ODE.Jacobi.a5b K) :=
    oaC n
      (lt_min hR (Poincare.ODE.Jacobi.eKy K)) _
  obtain ⟨Φ, hΦ, hsource, htarget, ads⟩ :=
    g.trK p hR cff L e
      hL he he0 hed (fun w hw => (ow w hw).1)
      (fun w hw => by simpa using ((ow w hw).2 1 (by simp)).2) hρ hρR
      (fun w hw => hbij w (Metric.ball_subset_ball hρs.le hw)) hinj
  refine ⟨hρ, hρR, L, Φ, hsource, htarget, ?_, hL, ?_, ?_, ?_⟩
  · rw [hΦ, he0]
  · simpa only [hΦ] using hed
  · simpa only [hΦ] using (fun w hw => (ow w hw).1)
  · simpa only [hΦ] using ads
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT.aO
open Poincare.aCt
variable {m : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qq M] [Qp M] [BorelSpace M]
  [Qd (Qa ℝ (Fin (m + 1))) M]
  [Qe (𝓡 (m + 1)) ∞ M] {g : RiemannianMetric (m + 1) M}
theorem nQq (D : aO g)
    (hm : 0 < m) (hcomplete : mC g) (m5 : D.bKS)
    (p : M) (A : ℝ) (hA : 0 < A) (φ : M → ℝ)
    (hφ : Qh (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ φ)
    (hc : Qt φ) (hφ0 : ∀ x, 0 ≤ φ x)
    (tqW : ∀ x ∈ tsupport φ, A ≤ (g.edist p x).toReal) :
    (∫ x, (g.edist p x).toReal * D.laplacian φ x ∂g.e6) ≤
      (m : ℝ) / A * ∫ x, φ x ∂g.e6 := by
  classical
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn (g.aSv p).continuousOn
  let r := max C 0 + 1
  have hr : 0 < r := by dsimp [r]; linarith [le_max_right C 0]
  have hsupport : tsupport φ ⊆ g.ball p r := by
    intro x hx
    have hxC : (g.edist p x).toReal ≤ C := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg] using hC x hx
    change g.edist p x < ENNReal.ofReal r
    apply (ENNReal.toReal_lt_toReal (g.edist_ne_top p x) ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal hr.le]
    dsimp [r]
    linarith [le_max_left C 0]
  let R := r + 1
  have hrR : r < R := by dsimp [R]; linarith
  have hR : 0 < R := hr.trans hrR
  have hcompact := g.aLd hcomplete p R
  obtain ⟨L, e, hL, he, he0, hed, ow, j8, hinj, _⟩ :=
    oag g p (by omega) hR hcompact
  have hcover := fb8 g p hR hcompact L e hL he0 hed
    (fun v hv => (ow v hv).1)
  let S := aC2 (fun v => g.edist p (e v)) R
  let T := aVz S R
  let F := fun x => mvfderiv (𝓡 (m + 1)) (fun y => (g.edist p y).toReal) x (D.gradient φ x)
  let P := fun (f : M → ℝ)
      (θ : Metric.sphere (0 : Qa ℝ (Fin (m + 1))) 1) (t : ℝ) =>
    t ^ m * (S \ T).indicator (fun v => f (e v) * g.zR e v)
      (t • (θ : Qa ℝ (Fin (m + 1))))
  let Q := fun (f : M → ℝ) θ => ∫ t in Ioo (0 : ℝ) r, P f θ t
  let H := fun (θ : Metric.sphere (0 : Qa ℝ (Fin (m + 1))) 1) (t : ℝ) =>
    (S \ T).indicator (g.zR e)
      (t • (θ : Qa ℝ (Fin (m + 1))))
  have hP (f : M → ℝ) (θ) (t) :
      P f θ t = (t ^ m * H θ t) * f (e (t • (θ : Qa ℝ (Fin (m + 1))))) := by
    dsimp [P, H]
    rw [indicator_mul_right]
    ring
  have hH (θ) (t) : 0 ≤ H θ t := by
    exact indicator_nonneg (fun _ _ => Real.sqrt_nonneg _) _
  obtain ⟨bzV, alh⟩ := D.tqX p hφ hc
  have kUe : Integrable φ g.e6 := hφ.continuous.integrable_of_hasCompactSupport hc
  have avB : ∀ x ∉ g.ball p r, F x = 0 := by
    intro x hx
    have hnot : x ∉ tsupport φ := fun hs => hx (hsupport hs)
    simp only [F, D.bVB hnot, map_zero]
  have crm : ∀ x ∉ g.ball p r, φ x = 0 := by
    intro x hx
    exact image_eq_zero_of_notMem_tsupport (fun hs => hx (hsupport hs))
  have aA8 (f : M → ℝ) (hi : Integrable f g.e6)
      (hz : ∀ x ∉ g.ball p r, f x = 0) :
      (∫ x, f x ∂g.e6) = ∫ θ, Q f θ ∂volume.toSphere := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    simpa only [Q, P, S, T, Nat.add_sub_cancel] using
      tqY g p (by omega) hr hrR.le he hcover j8 hinj hi.integrableOn
  have bCh (f : M → ℝ) (hi : Integrable f g.e6) :
      Integrable (Q f) volume.toSphere := by
    simpa only [Q, P, S, T, Nat.add_sub_cancel] using
      tqZ g p hr hrR.le he hcover j8 hinj hi.integrableOn
  have hae := tq0 g p hr hrR.le he hcover j8 hinj
    (ae_restrict_of_ae (g.tq1 p))
  have acX : ∀ᵐ θ ∂volume.toSphere, Q F θ =
      ∫ t in Ioo (0 : ℝ) r, (t ^ m * H θ t) *
        deriv (fun s => φ (e (s • (θ : Qa ℝ (Fin (m + 1)))))) t := by
    filter_upwards [hae] with θ hθ
    apply integral_congr_ae
    filter_upwards [hθ, ae_restrict_mem measurableSet_Ioo] with t ht htr
    rw [hP]
    by_cases hh : H θ t = 0
    · simp [hh]
    · have htS : t • (θ : Qa ℝ (Fin (m + 1))) ∈ S \ T := by
        by_contra hnot
        exact hh (indicator_of_notMem hnot _)
      congr 1
      exact g.tq2 D he
        (fun v hv s hs => ((ow v hv).2 s hs).1)
        (fun v hv s hs => ((ow v hv).2 s hs).2)
        (mem_sphere_zero_iff_norm.mp θ.property) htr.1 htS (ht hh)
        ((hφ _).mdifferentiableAt (by simp))
  have tq3 (θ : Metric.sphere (0 : Qa ℝ (Fin (m + 1))) 1)
      (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) r) :
      (m : ℝ) / t * φ (e (t • θ.val)) *
          (t ^ m * H θ t) ≤ (m : ℝ) / A * P φ θ t := by
    rw [hP]
    by_cases hh : H θ t = 0
    · simp [hh]
    by_cases hz : φ (e (t • θ.val)) = 0
    · simp [hz]
    have htS : t • (θ : Qa ℝ (Fin (m + 1))) ∈ S \ T := by
      by_contra hnot
      exact hh (indicator_of_notMem hnot _)
    have hd : (g.edist p (e (t • θ.val))).toReal = t := by
      have hdist : g.edist p (e (t • θ.val)) = ENNReal.ofReal ‖t • θ.val‖ := htS.1.2
      rw [hdist, ENNReal.toReal_ofReal (norm_nonneg _), norm_smul,
        mem_sphere_zero_iff_norm.mp θ.property, mul_one, Real.norm_of_nonneg ht.1.le]
    have hAt : A ≤ t := by
      rw [← hd]
      exact tqW _ (subset_tsupport _ hz)
    have hfrac : (m : ℝ) / t ≤ (m : ℝ) / A :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) hA hAt
    have hmul := mul_le_mul_of_nonneg_right hfrac
      (mul_nonneg (hφ0 (e (t • θ.val))) (mul_nonneg (pow_nonneg ht.1.le m) (hH θ t)))
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hmul
  have tq4 : ∀ᵐ θ ∂volume.toSphere, IntegrableOn (P φ θ) (Ioo (0 : ℝ) r) := by
    simpa only [P, S, T, Nat.add_sub_cancel] using
      tq5 g p hr hrR.le he hcover j8 hinj kUe.integrableOn
  have hineq : ∀ᵐ θ ∂volume.toSphere, -Q F θ ≤ (m : ℝ) / A * Q φ θ := by
    filter_upwards [acX, tq4] with θ hθ hiθ
    have hrad := g.tq7 D hm hr hrR hL he he0 hed ow
      (fun x _ v => m5 x v) θ hφ hφ0
    rw [hθ]
    apply hrad.trans
    calc
      _ ≤ ∫ t in Ioo (0 : ℝ) r, (m : ℝ) / A * P φ θ t := by
        apply integral_mono_of_nonneg ?_ (hiθ.const_mul _) ?_
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          exact mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) ht.1.le) (hφ0 _))
            (mul_nonneg (pow_nonneg ht.1.le _) (hH θ t))
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          exact tq3 θ t ht
      _ = (m : ℝ) / A * Q φ θ := integral_const_mul _ _
  rw [alh]
  change -(∫ x, F x ∂g.e6) ≤ (m : ℝ) / A * ∫ x, φ x ∂g.e6
  rw [aA8 F bzV avB, aA8 φ kUe crm, ← integral_neg, ← integral_const_mul]
  exact integral_mono_ae (bCh F bzV).neg ((bCh φ kUe).const_mul _) hineq
end PoincareMT.aO
end
end
section
set_option backward.isDefEq.respectTransparency true
set_option autoImplicit true
noncomputable section
open Set
open scoped Manifold ContDiff
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qk M] [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
theorem tqJ
    (g : RiemannianMetric n M) (D : aO g)
    (hcomplete : mC g) (hsec : D.ahW)
    {γ σ : ℝ → M} {p : M} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hγ : g.og γ (Icc 0 a)) (hσ : g.og σ (Icc 0 b))
    (hγ0 : γ 0 = p) (hσ0 : σ 0 = p)
    (bRT : ∀ s ∈ Icc 0 a,
      g.cV (γ s) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1) = 1)
    (emW : ∀ t ∈ Icc 0 b,
      g.cV (σ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) σ t 1) = 1)
    (bgH : ∀ s ∈ Icc 0 a, ∀ t ∈ Icc 0 a,
      g.edist (γ s) (γ t) = ENNReal.ofReal |s - t|)
    (d2W : ∀ s ∈ Icc 0 b, ∀ t ∈ Icc 0 b,
      g.edist (σ s) (σ t) = ENNReal.ofReal |s - t|) :
    (g.edist (γ a) (σ b)).toReal ^ 2 ≤ a ^ 2 + b ^ 2 - 2 * a * b *
      g.inner p (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 0 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) σ 0 1) ∧
    ∀ s ∈ Icc 0 a, ∀ t ∈ Icc 0 b,
      (g.edist (γ s) (σ t)).toReal ^ 2 ≥ s ^ 2 + t ^ 2 -
        2 * s * t * ((a ^ 2 + b ^ 2 - (g.edist (γ a) (σ b)).toReal ^ 2) /
          (2 * a * b)) := by
  exact ⟨g.n99 D hcomplete hsec ha hb hγ hσ hγ0 hσ0 emW bgH d2W,
    g.oaa D hcomplete hsec ha hb hγ hσ hγ0 hσ0
      bRT emW bgH d2W⟩
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem toh (D : aO g)
    {U : Set M} (hU : IsOpen U) {f : M → ℝ}
    (hf : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ f U)
    {γ : ℝ → M} (hγ : g.og γ (Icc 0 1))
    (hγU : MapsTo γ (Icc 0 1) U) {r μ : ℝ}
    (oM : ∀ t ∈ Icc (0 : ℝ) 1,
      g.cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) = r)
    (agQ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v : Qf (𝓡 n) (γ t),
      μ * g.inner (γ t) v v ≤ D.k8 f (γ t) v v) :
    f (γ 1) - f (γ 0) + μ * r ^ 2 / 2 ≤
      g.cV (γ 1) (D.gradient f (γ 1)) * r := by
  have hneg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v : Qf (𝓡 n) (γ t),
      D.k8 (fun y => -f y) (γ t) v v ≤ (-μ) * g.inner (γ t) v v := by
    intro t ht v
    have heq : D.k8 (fun y => -f y) (γ t) v v = -D.k8 f (γ t) v v := by
      simpa only [neg_one_mul] using D.ceg (-1) f (γ t) v v
    rw [heq, neg_mul]
    exact neg_le_neg (agQ t ht v)
  have hbound := D.kTF hU hf.neg hγ hγU oM hneg
  have hcs := D.b4x f (γ 1)
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 1 1)
  rw [oM 1 (by simp)] at hcs
  have habs := le_abs_self
    (mvfderiv (𝓡 n) f (γ 1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 1 1))
  have hE9 : mvfderiv (𝓡 n) (fun y => -f y) (γ 1) =
      -mvfderiv (𝓡 n) f (γ 1) := mvfderiv_neg
  rw [hE9, neg_apply] at hbound
  nlinarith
end PoincareMT.aO
end
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.RiemannianMetric
private theorem kHdₚ
    {n : ℕ} {M : Type*} [Qb M] [T3Space M] [Qk M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (hc : mC g) (p : M) (a b : ℝ) :
    Qr {y : M | a ≤ (g.edist p y).toReal ∧ (g.edist p y).toReal ≤ b} := by
  apply (g.aEl hc p b).of_isClosed_subset
  · exact (isClosed_le continuous_const (g.aSv p)).inter
      (isClosed_le (g.aSv p) continuous_const)
  · intro y hy
    exact (ENNReal.ofReal_toReal (g.edist_ne_top p y)).symm.le.trans
      (ENNReal.ofReal_le_ofReal hy.2)
theorem tqh
    {n : ℕ} {M : Type*} [TopologicalSpace M] [T3Space M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : PoincareMT.RiemannianMetric n M) (D : PoincareMT.aO g)
    (hcomplete : PoincareMT.mC g) {K : ℝ} (hK : 0 ≤ K)
    (hsec : ∀ y : M, ∀ v w : TangentSpace (𝓡 n) y,
      -K ≤ D.oH y v w)
    (p : M) {r R T ε η : ℝ} (hT : 0 < T) (hTr : T < r)
    (hε : 0 < ε) (hη : 0 < η) :
    let H := 4 / (3 * (r - T)) + K * (R + T) / 4 + η
    ∃ rho : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ rho ∧
      ∀ x : M, r ≤ (g.edist p x).toReal → (g.edist p x).toReal ≤ R →
        |rho x - (g.edist p x).toReal| ≤ ε ∧
        g.cV x (D.gradient rho x) ≤ 1 + η ∧
        (∀ v : TangentSpace (𝓡 n) x, D.k8 rho x v v ≤ H * g.inner x v v) ∧
        ∀ q : M, T ≤ (g.edist x q).toReal →
          ∃ w : TangentSpace (𝓡 n) x, g.cV x w = 1 ∧
            g.inner x (D.gradient rho x) w ≤
              -1 + ((g.edist p x).toReal + (g.edist x q).toReal -
                (g.edist p q).toReal + 2 * ε) / T + H * T / 2 := by
  dsimp only
  let S : Set M := {y | r - T ≤ (g.edist p y).toReal ∧
    (g.edist p y).toReal ≤ R + T}
  have hS : IsCompact S := kHdₚ g hcomplete p (r - T) (R + T)
  obtain ⟨rho, jD, zL, oR, agQ⟩ :=
    g.tpQ D hcomplete hK hsec p hS
      (sub_pos.mpr hTr) (fun y hy => hy.1) (fun y hy => hy.2) hε hη
  refine ⟨rho, jD, ?_⟩
  intro x hrx hRx
  have hxS : x ∈ S := ⟨by linarith, by linarith⟩
  refine ⟨zL x hxS, oR x hxS, agQ x hxS, ?_⟩
  intro q hTq
  have hball : ∀ y, (g.edist x y).toReal ≤ T → y ∈ S := by
    intro y hy
    have hdist := abs_le.mp (g.cYB p x y)
    exact ⟨by linarith [hdist.2], by linarith [hdist.1]⟩
  exact g.n93 D hcomplete p x q hT hTq
    jD (fun y hy => zL y (hball y hy)) (fun y hy => agQ y (hball y hy))
end PoincareMT.RiemannianMetric
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.RiemannianMetric
theorem n94
    {n : ℕ} {M : ℕ → Type*} [∀ j, Qb (M j)]
    [∀ j, T3Space (M j)] [∀ j, Qq (M j)]
    [∀ j, Qd (Qa ℝ (Fin n)) (M j)]
    [∀ j, Qe (𝓡 n) ∞ (M j)]
    (g : ∀ j, RiemannianMetric n (M j)) (D : ∀ j, aO (g j))
    (hc : ∀ j, mC (g j)) {K : ℝ} (hK : 0 ≤ K)
    (hsec : ∀ j (x : M j) (v w : Qf (𝓡 n) x),
      -K ≤ (D j).oH x v w)
    (p y q : ∀ j, M j) {a l d c : ℝ}
    (ha : Tendsto (fun j => ((g j).edist (p j) (y j)).toReal) atTop (𝓝 a))
    (hl : Tendsto (fun j => ((g j).edist (y j) (q j)).toReal) atTop (𝓝 l))
    (hd : Tendsto (fun j => ((g j).edist (p j) (q j)).toReal) atTop (𝓝 d))
    (hl0 : 0 < l) (aHg : l < a)
    (hinc : c < (d - a) / l - (4 / (3 * (a - l)) + K * (a + l) / 4) * l / 2) :
    ∀ᶠ j in atTop, ∀ s : ℝ, 0 < s → ∃ z : M j,
      ((g j).edist (y j) z).toReal < s ∧
        c * ((g j).edist (y j) z).toReal <
          ((g j).edist (p j) z).toReal - ((g j).edist (p j) (y j)).toReal := by
  have hden : (3 : ℝ) * (a - l) ≠ 0 := by positivity
  have hH : Tendsto
      (fun j => 4 / (3 * (((g j).edist (p j) (y j)).toReal -
          ((g j).edist (y j) (q j)).toReal)) +
        K * (((g j).edist (p j) (y j)).toReal +
          ((g j).edist (y j) (q j)).toReal) / 4)
      atTop (𝓝 (4 / (3 * (a - l)) + K * (a + l) / 4)) :=
    (tendsto_const_nhds.div ((ha.sub hl).const_mul 3) hden).add
      (((ha.add hl).const_mul K).div_const 4)
  have aby : Tendsto
      (fun j => (((g j).edist (p j) (q j)).toReal -
          ((g j).edist (p j) (y j)).toReal) / ((g j).edist (y j) (q j)).toReal -
        (4 / (3 * (((g j).edist (p j) (y j)).toReal -
            ((g j).edist (y j) (q j)).toReal)) +
          K * (((g j).edist (p j) (y j)).toReal +
            ((g j).edist (y j) (q j)).toReal) / 4) *
              ((g j).edist (y j) (q j)).toReal / 2)
      atTop (𝓝 ((d - a) / l - (4 / (3 * (a - l)) + K * (a + l) / 4) * l / 2)) :=
    ((hd.sub ha).div hl hl0.ne').sub ((hH.mul hl).div_const 2)
  filter_upwards [hl.eventually (lt_mem_nhds hl0),
    (ha.sub hl).eventually (lt_mem_nhds (sub_pos.mpr aHg)),
    aby.eventually (lt_mem_nhds hinc)] with j hlj tqB tqC
  let : Qk (M j) := { toNonempty := ⟨p j⟩ }
  exact (g j).tpW
    (D j) (hc j) hK (hsec j) (p j) (y j) (q j) hlj (sub_pos.mp tqB) tqC
end PoincareMT.RiemannianMetric
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.RiemannianMetric
private theorem tqi {s δ : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hδ : 0 < δ) (g6S : δ ≤ 1 / 16) :
    0 < 1 - 2 * δ ^ 2 ∧ 9 / 10 ≤ 1 - 2 * δ ^ 2 ∧
      0 < δ * s / 8 ∧ δ * s / 8 ≤ s / 4 ∧
      16 / (9 * s) + 3 * s / 4 + δ ^ 2 ≤ 3 / s ∧
      (7 * δ ^ 2 * s) / (δ * s / 8) +
        (4 / s) * (δ * s / 8) / 2 ≤ 64 * δ := by
  have hd2 : δ ^ 2 ≤ 1 / 256 := by nlinarith
  have hs2 : s ^ 2 ≤ 1 := by nlinarith
  have hd2s : δ ^ 2 * s ≤ 1 / 256 := by
    exact (mul_le_mul_of_nonneg_left hs1 (sq_nonneg δ)).trans (by simpa using hd2)
  refine ⟨by nlinarith, by nlinarith, by positivity, by nlinarith, ?_, ?_⟩
  · apply (mul_le_mul_iff_right₀ hs).mp
    have hleft : s * (16 / (9 * s) + 3 * s / 4 + δ ^ 2) =
        16 / 9 + 3 * s ^ 2 / 4 + δ ^ 2 * s := by field_simp
    have hright : s * (3 / s) = 3 := by field_simp
    rw [hleft, hright]
    nlinarith
  · have heq : (7 * δ ^ 2 * s) / (δ * s / 8) +
        (4 / s) * (δ * s / 8) / 2 = 56 * δ + δ / 4 := by
      field_simp
      ring
    rw [heq]
    linarith
private theorem tqj
    {n : ℕ} {M : Type*} [TopologicalSpace M] [T3Space M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (D : aO g) (hc : mC g)
    {f : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    {T : Set M} (hT : IsCompact T) {t s δ : ℝ} (hs : 0 < s)
    (hδ : 0 < δ) (hc0 : 0 < 1 - 2 * δ ^ 2) (hc9 : 9 / 10 ≤ 1 - 2 * δ ^ 2)
    (o8 : ∀ x ∈ T, s ≤ t - f x ∧ t - f x ≤ 2 * s) :
    letI := g.toMetricSpace
    (∀ x ∈ T, ∀ y ∈ Metric.closedBall x (4 * s),
      1 - δ ^ 2 ≤ g.cV y (D.gradient f y) ∧
        g.cV y (D.gradient f y) ≤ 1) →
    ∀ y ∈ Metric.cthickening (s / 4) T,
      (f ⁻¹' {t}).Nonempty ∧
      t - f y ≤ Metric.infDist y (f ⁻¹' {t}) ∧
      3 * s / 4 ≤ Metric.infDist y (f ⁻¹' {t}) ∧
      Metric.infDist y (f ⁻¹' {t}) ≤ 3 * s ∧
      Metric.infDist y (f ⁻¹' {t}) - (t - f y) ≤ 5 * δ ^ 2 * s := by
  let := g.toMetricSpace
  intro oR y hy
  have hy' : y ∈ ⋃ a ∈ T, Metric.closedBall a (s / 4) := by
    rw [← hT.cthickening_eq_biUnion_closedBall (by positivity : 0 ≤ s / 4)]
    exact hy
  obtain ⟨a, ha, hay⟩ := mem_iUnion₂.mp hy'
  have tqk : dist y a ≤ s / 4 := hay
  have tql : (g.edist a y).toReal ≤ s / 4 := by
    change dist a y ≤ s / 4
    simpa only [dist_comm] using tqk
  have hvalue := g.e8V hc hf a y
    (L := 1) (by
      intro z hz
      apply (oR a ha z ?_).2
      apply Metric.mem_closedBall.mpr
      have hz' : dist z a ≤ (g.edist a y).toReal := hz
      linarith)
  simp only [NNReal.coe_one, one_mul] at hvalue
  have habs : |f y - f a| ≤ s / 4 := hvalue.trans tql
  have n97 : 3 * s / 4 ≤ t - f y ∧ t - f y ≤ 9 * s / 4 := by
    obtain ⟨hlo, hhi⟩ := abs_le.mp habs
    obtain ⟨ha1, ha2⟩ := o8 a ha
    constructor <;> linarith
  have hquot : (t - f y) / (1 - 2 * δ ^ 2) ≤ 5 * s / 2 := by
    apply (div_le_iff₀ hc0).mpr
    nlinarith
  obtain ⟨hne, j4⟩ := g.sWP hc hf y (t := t) hc0
    (by linarith [n97.1]) (by
      intro z hz _
      have hz' : dist z y < (t - f y) / (1 - 2 * δ ^ 2) := hz
      have hza : dist z a ≤ 4 * s := by
        have htri := dist_triangle z y a
        linarith
      have nW := (oR a ha z (Metric.mem_closedBall.mpr hza)).1
      change 1 - 2 * δ ^ 2 < g.cV z (D.gradient f z)
      nlinarith [sq_pos_of_pos hδ])
  have jnk := j4.trans hquot
  have jG := g.sWR hc hf hne y
    (L := 1) (by
      intro z hz
      have hz' : dist z y ≤ Metric.infDist y (f ⁻¹' {t}) := hz
      apply (oR a ha z (Metric.mem_closedBall.mpr ?_)).2
      have htri := dist_triangle z y a
      linarith)
  simp only [NNReal.coe_one, one_mul] at jG
  have hmul := (le_div_iff₀ hc0).mp j4
  have aDz := mul_le_mul_of_nonneg_left jnk (show 0 ≤ 2 * δ ^ 2 by positivity)
  refine ⟨hne, jG, n97.1.trans jG, by linarith, ?_⟩
  nlinarith
theorem nOv
    {n : ℕ} {M : Type*} [TopologicalSpace M] [T3Space M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : PoincareMT.RiemannianMetric n M) (D : PoincareMT.aO g)
    (hc : PoincareMT.mC g)
    (hsec : ∀ x : M, ∀ v w : TangentSpace (𝓡 n) x,
      -1 ≤ D.oH x v w)
    {f : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    {T : Set M} (hT : IsCompact T) {t s δ H : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hδ : 0 < δ) (g6S : δ ≤ 1 / 16)
    (hH : 0 ≤ H) (hHs : H * s ≤ 1)
    (o8 : ∀ x ∈ T, s ≤ t - f x ∧ t - f x ≤ 2 * s) :
    letI := g.toMetricSpace
    (∀ x ∈ T, ∀ y ∈ Metric.closedBall x (4 * s),
      1 - δ ^ 2 ≤ g.cV y (D.gradient f y) ∧
      g.cV y (D.gradient f y) ≤ 1 ∧
      ∀ v : TangentSpace (𝓡 n) y, D.k8 f y v v ≤ H * g.inner y v v) →
    ∃ rho : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ rho ∧
      ∀ x ∈ T,
        |rho x - Metric.infDist x (f ⁻¹' {t})| ≤ δ ^ 2 * s ∧
        g.cV x (D.gradient rho x) ≤ 1 + δ ^ 2 ∧
        (∀ v : TangentSpace (𝓡 n) x,
          D.k8 rho x v v ≤ (3 / s) * g.inner x v v) ∧
        g.cV x (D.gradient f x + D.gradient rho x) ≤ 64 * δ := by
  let := g.toMetricSpace
  let : ProperSpace M := g.a0j hc
  intro adr
  rcases eq_empty_or_nonempty T with jhG | bqc
  · refine ⟨fun _ => 0, contMDiff_const, ?_⟩
    simp only [jhG, mem_empty_iff_false, false_implies, implies_true]
  obtain ⟨hc0, hc9, hR, a2H, hcoef, hnum⟩ :=
    tqi hs hs1 hδ g6S
  let B := Metric.cthickening (s / 4) T
  have hTB : T ⊆ B := Metric.self_subset_cthickening T
  have hB : IsCompact B := hT.cthickening
  have adh := tqj g D hc hf hT hs hδ hc0 hc9 o8
    (fun x hx y hy => ⟨(adr x hx y hy).1, (adr x hx y hy).2.1⟩)
  obtain ⟨x0, hx0⟩ := bqc
  have hSne : (f ⁻¹' {t}).Nonempty := (adh x0 (hTB hx0)).1
  have hclosed : IsClosed (f ⁻¹' {t}) := isClosed_singleton.preimage hf.continuous
  obtain ⟨rho, jD, zL, oR, agQ⟩ :=
    g.n9N D hc (by norm_num : (0 : ℝ) ≤ 1)
      hsec (f ⁻¹' {t}) hclosed hSne hB (by positivity : 0 < 3 * s / 4)
      (by positivity : 0 < δ ^ 2 * s) (by positivity : 0 < δ ^ 2)
      (fun y hy => (adh y hy).2.2.1) (fun y hy => (adh y hy).2.2.2.1)
  have aB6 : 4 / (3 * (3 * s / 4)) + 1 * (3 * s) / 4 + δ ^ 2 ≤ 3 / s := by
    have heq : 4 / (3 * (3 * s / 4)) + 1 * (3 * s) / 4 + δ ^ 2 =
        16 / (9 * s) + 3 * s / 4 + δ ^ 2 := by ring
    rw [heq]
    exact hcoef
  have hinner (y : M) (v : TangentSpace (𝓡 n) y) : 0 ≤ g.inner y v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (g.pos y v hv).le
  have n98 (y : M) (hy : y ∈ B) (v : TangentSpace (𝓡 n) y) :
      D.k8 rho y v v ≤ (3 / s) * g.inner y v v :=
    (agQ y hy v).trans (mul_le_mul_of_nonneg_right aB6 (hinner y v))
  have tqm (y : M) (hy : y ∈ B) :
      t - δ ^ 2 * s ≤ f y + rho y := by
    have oW := (adh y hy).2.1
    have he := (abs_le.mp (zL y hy)).1
    linarith
  have tqn (y : M) (hy : y ∈ B) :
      f y + rho y ≤ t + 6 * δ ^ 2 * s := by
    have oW := (adh y hy).2.2.2.2
    have he := (abs_le.mp (zL y hy)).2
    linarith
  have bpX : H ≤ 1 / s := (le_div_iff₀ hs).mpr hHs
  have tqo : 0 ≤ 4 / s :=
    hH.trans (bpX.trans (div_le_div_of_nonneg_right (by norm_num) hs.le))
  refine ⟨rho, jD, ?_⟩
  intro x hx
  refine ⟨zL x (hTB hx), oR x (hTB hx), n98 x (hTB hx), ?_⟩
  have dlm (y : M) (hxy : g.edist x y ≤ ENNReal.ofReal (δ * s / 8)) :
      y ∈ B ∧ y ∈ Metric.closedBall x (4 * s) := by
    have hdist : dist y x ≤ δ * s / 8 := by
      rw [dist_comm]
      change (g.edist x y).toReal ≤ δ * s / 8
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hxy).trans_eq
        (ENNReal.toReal_ofReal hR.le)
    refine ⟨Metric.closedBall_subset_cthickening hx (s / 4)
      (Metric.mem_closedBall.mpr (hdist.trans a2H)), ?_⟩
    apply Metric.mem_closedBall.mpr
    linarith
  have aE5 := D.sHO (f := fun y => f y + rho y) hc x hR
    (by positivity : 0 ≤ 7 * δ ^ 2 * s) tqo
    isOpen_univ (fun _ _ => mem_univ _) (hf.add jD).contMDiffOn
    (by
      intro y hy
      have nW := tqm y (dlm y hy).1
      have tW := tqn x (hTB hx)
      linarith)
    (by
      intro y hy v
      rw [D.g6V hf jD]
      have hfH := (adr x hx y (dlm y hy).2).2.2 v
      have tqp := n98 y (dlm y hy).1 v
      have hbound := mul_le_mul_of_nonneg_right bpX (hinner y v)
      calc
        _ ≤ (1 / s) * g.inner y v v + (3 / s) * g.inner y v v :=
          add_le_add (hfH.trans hbound) tqp
        _ = (4 / s) * g.inner y v v := by ring)
  rw [D.e8U ((hf x).mdifferentiableAt (by simp))
    ((jD x).mdifferentiableAt (by simp))] at aE5
  exact aE5.trans hnum
end PoincareMT.RiemannianMetric
end
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
theorem PoincareMT.aO.tp7
    {n : ℕ} {M : Type*} [Qb M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    {g : PoincareMT.RiemannianMetric n M} (D : PoincareMT.aO g)
    {U : Set M} (hU : IsOpen U) {f h : M → ℝ}
    (hf : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ f U)
    (hh : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ h U)
    {γ : ℝ → M} (hγ : g.og γ (Icc 0 1))
    (hγU : MapsTo γ (Icc 0 1) U) {r η C : ℝ}
    (hr : 0 ≤ r) (hη : 0 ≤ η) (hC : 0 ≤ C)
    (oM : ∀ t ∈ Icc (0 : ℝ) 1,
      g.cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) = r)
    (hpair : ∀ t ∈ Icc (0 : ℝ) 1,
      g.cV (γ t) (D.gradient f (γ t) + D.gradient h (γ t)) ≤ η)
    (kT0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v : Qf (𝓡 n) (γ t),
      D.k8 f (γ t) v v ≤ C * g.inner (γ t) v v)
    (kT1 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v : Qf (𝓡 n) (γ t),
      D.k8 h (γ t) v v ≤ C * g.inner (γ t) v v)
    :
    |mvfderiv (𝓡 n) f (γ 1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 1 1)| ≤
        2 * η * r + |f (γ 1) - f (γ 0)| + C * r ^ 2 / 2 ∧
      |mvfderiv (𝓡 n) h (γ 1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 1 1)| ≤
        2 * η * r + |f (γ 1) - f (γ 0)| + C * r ^ 2 / 2 := by
  let V := fun t => mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1
  let F := fun t => mvfderiv (𝓡 n) f (γ t) (V t)
  let H := fun t => mvfderiv (𝓡 n) h (γ t) (V t)
  have hdf (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun s => f (γ s)) (F t) t := by
    exact (((hf.contMDiffAt (hU.mem_nhds (hγU ht))).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp t
      ((hγ.contMDiffAt ht).mdifferentiableAt (by simp)).hasMFDerivAt
      ).hasFDerivAt.hasDerivAt
  have hdh (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun s => h (γ s)) (H t) t := by
    exact (((hh.contMDiffAt (hU.mem_nhds (hγU ht))).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp t
      ((hγ.contMDiffAt ht).mdifferentiableAt (by simp)).hasMFDerivAt
      ).hasFDerivAt.hasDerivAt
  have hsum (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : |F t + H t| ≤ η * r := by
    let : Bundle.RiemannianBundle (Qf (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    have heq : g.inner (γ t) (D.gradient f (γ t) + D.gradient h (γ t)) (V t) =
        F t + H t := by
      rw [map_add, add_apply, D.aha, D.aha]
    rw [← heq]
    calc
      _ ≤ g.cV (γ t) (D.gradient f (γ t) + D.gradient h (γ t)) *
          g.cV (γ t) (V t) :=
        abs_real_inner_le_norm (D.gradient f (γ t) + D.gradient h (γ t)) (V t)
      _ ≤ η * r := by
        rw [oM t ht]
        exact mul_le_mul_of_nonneg_right (hpair t ht) hr
  have j6 := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => ((hdf t ht).add (hdh t ht)).hasDerivWithinAt)
    (fun t ht => by simpa only [Real.norm_eq_abs] using hsum t ht)
    (by simp : (0 : ℝ) ∈ Icc 0 1) (by simp : (1 : ℝ) ∈ Icc 0 1)
  have hdiff : |(f (γ 1) + h (γ 1)) - (f (γ 0) + h (γ 0))| ≤ η * r := by
    simpa only [Pi.add_apply, Real.norm_eq_abs, sub_zero, abs_one, mul_one] using j6
  have hF := D.kTF hU hf hγ hγU oM kT0
  have hH := D.kTF hU hh hγ hγU oM kT1
  have aeZM := abs_le.mp (hsum 1 (by simp))
  have n90 := abs_le.mp hdiff
  have hηr : 0 ≤ η * r := mul_nonneg hη hr
  have hCr : 0 ≤ C * r ^ 2 / 2 := by positivity
  change F 1 ≤ _ at hF
  change H 1 ≤ _ at hH
  have jky := abs_le.mp (le_refl |f (γ 1) - f (γ 0)|)
  change |F 1| ≤ _ ∧ |H 1| ≤ _
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem tp1
    {n : ℕ} {M : Type*} [Qb M] [T3Space M] [Qk M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (D : aO g)
    (hc : mC g) {γ : ℝ → M}
    (hγ : g.og γ (Icc 0 1)) (hneq : γ 0 ≠ γ 1)
    (hmin : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      g.edist (γ s) (γ t) = ENNReal.ofReal |s - t| * g.edist (γ 0) (γ 1))
    {V : Set M} (hV : IsOpen V) {f h : M → ℝ}
    (hf : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ f V)
    (hh : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ h V)
    (hγV : MapsTo γ (Icc 0 1) V) {η C : ℝ} (hη : 0 ≤ η) (hC : 0 ≤ C)
    (hpair : ∀ t ∈ Icc (0 : ℝ) 1,
      g.cV (γ t) (D.gradient f (γ t) + D.gradient h (γ t)) ≤ η)
    (kT0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v : Qf (𝓡 n) (γ t),
      D.k8 f (γ t) v v ≤ C * g.inner (γ t) v v)
    (kT1 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v : Qf (𝓡 n) (γ t),
      D.k8 h (γ t) v v ≤ C * g.inner (γ t) v v)
    :
    ∃ (U : Set M) (rho : M → ℝ), IsOpen U ∧ γ 1 ∈ U ∧
      Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ rho U ∧
      rho (γ 1) = (g.edist (γ 0) (γ 1)).toReal ∧
      (∀ y ∈ U, (g.edist (γ 0) y).toReal ≤ rho y) ∧
      D.gradient rho (γ 1) = (g.edist (γ 0) (γ 1)).toReal⁻¹ •
        mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 1 1 ∧
      g.inner (γ 1) (D.gradient rho (γ 1)) (D.gradient rho (γ 1)) = 1 ∧
      |g.inner (γ 1) (D.gradient rho (γ 1)) (D.gradient f (γ 1))| ≤
        2 * η + |f (γ 1) - f (γ 0)| / (g.edist (γ 0) (γ 1)).toReal +
          C * (g.edist (γ 0) (γ 1)).toReal / 2 ∧
      |g.inner (γ 1) (D.gradient rho (γ 1)) (D.gradient h (γ 1))| ≤
        2 * η + |f (γ 1) - f (γ 0)| / (g.edist (γ 0) (γ 1)).toReal +
          C * (g.edist (γ 0) (γ 1)).toReal / 2 := by
  obtain ⟨U, rho, hU, hxU, jD, ayF, j4, oR, hunit⟩ :=
    g.n9Z D hc hγ hneq hmin
  let d := (g.edist (γ 0) (γ 1)).toReal
  have hd : 0 < d := by
    let := g.toMetricSpace
    exact dist_pos.mpr hneq
  have hsq : g.inner (γ 1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 1 1)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 1 1) = d ^ 2 := by
    have hu := hunit
    simp only [oR, map_smul, smul_apply, smul_eq_mul] at hu
    change d⁻¹ * (d⁻¹ * _) = 1 at hu
    field_simp [hd.ne'] at hu
    nlinarith
  have kT2 : g.cV (γ 1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 1 1) = d := by
    change Real.sqrt _ = d
    rw [hsq, Real.sqrt_sq hd.le]
  have oM (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      g.cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) = d := by
    have hb := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs => (hγ.b8X hs).hasDerivWithinAt)
      (fun _ _ => (by simp : ‖(0 : ℝ)‖ ≤ (0 : ℝ))) (by simp : (1 : ℝ) ∈ Icc 0 1) ht
    have heq : g.cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) =
        g.cV (γ 1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 1 1) := by
      simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using hb
    exact heq.trans kT2
  obtain ⟨aDS, c8J⟩ := D.tp7
    hV hf hh hγ hγV hd.le hη hC oM hpair kT0 kT1
  have aE3 (φ : M → ℝ)
      (hb : |mvfderiv (𝓡 n) φ (γ 1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 1 1)| ≤
        2 * η * d + |f (γ 1) - f (γ 0)| + C * d ^ 2 / 2) :
      |g.inner (γ 1) (D.gradient rho (γ 1)) (D.gradient φ (γ 1))| ≤
        2 * η + |f (γ 1) - f (γ 0)| / d + C * d / 2 := by
    rw [oR, map_smul, smul_apply, smul_eq_mul, g.symm, D.aha,
      abs_mul, abs_of_nonneg (inv_nonneg.mpr hd.le)]
    calc
      _ ≤ d⁻¹ * (2 * η * d + |f (γ 1) - f (γ 0)| + C * d ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hd.le)
      _ = 2 * η + |f (γ 1) - f (γ 0)| / d + C * d / 2 := by field_simp
  exact ⟨U, rho, hU, hxU, jD, ayF, j4, oR, hunit,
    aE3 f aDS, aE3 h c8J⟩
end PoincareMT.RiemannianMetric
end
section
noncomputable section
open Set MeasureTheory Filter
open scoped Manifold ContDiff Topology InnerProductSpace BoundedContinuousFunction
namespace PoincareMT.aO.Dirichlet
open Boundary Poincare.Analysis.Dirichlet.Kernel
variable {n : ℕ} [NeZero n] {M : Type*} [Qb M]
  [Qp M] [BorelSpace M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {Ω : Set M}
variable (D : aO g) (S : Poincare.Manifold.auB n Ω)
private theorem tmt (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (x : M) :
    aOk (av1 D S 0 (s + t) (add_pos hs ht)) x =
      bEY D Ω (Nat.pos_of_ne_zero (NeZero.ne n)) S.isOpen S.isCompact_closure
        t.toNNReal (aOk (av1 D S 0 s hs) x) := by
  apply ext_inner_right ℝ
  intro f
  rw [cGS, fGF D S 0 s t hs ht]
  rw [(hA8 D Ω (Nat.pos_of_ne_zero (NeZero.ne n))
    S.isOpen S.isCompact_closure t.toNNReal).isSymmetric.apply_clm]
  exact (cGS (av1 D S 0 s hs) x _).symm
private theorem tmu {s : ℝ} (hs : 0 < s) (x : M)
    (hdiag : aEs D S (s + s) (add_pos hs hs) x x = 0) :
    aOk (av1 D S 0 s hs) x = 0 := by
  have hi : inner ℝ (aOk (av1 D S 0 s hs) x)
      (aOk (av1 D S 0 s hs) x) = 0 := by
    rw [← jmO D S s s hs hs x x]
    exact hdiag
  exact inner_self_eq_zero.mp hi
theorem kTf (t : ℝ) (ht : 0 < t) (x : M) (hx : x ∈ Ω) :
    0 < aEs D S t ht x x := by
  by_contra hnot
  have hdiag : aEs D S t ht x x = 0 :=
    le_antisymm (le_of_not_gt hnot) (dN6 D S t ht x x)
  let a : ℕ → ℝ := fun m => t / (2 : ℝ) ^ (m + 1)
  have ha_pos : ∀ m, 0 < a m := fun m => div_pos ht (pow_pos (by norm_num) _)
  have hsplit : ∀ m, a m = a (m + 1) + a (m + 1) := by
    intro m
    dsimp [a]
    rw [show m + 1 + 1 = (m + 1) + 1 by omega, pow_succ]
    field_simp
    ring
  have hrow : ∀ m, aOk
      (av1 D S 0 (a m) (ha_pos m)) x = 0 := by
    intro m
    induction m with
    | zero =>
        have hs : a 0 = t / 2 := by simp [a]
        apply tmu D S (ha_pos 0) x
        simpa [hs, add_halves] using hdiag
    | succ m ihm =>
        let r := a (m + 1)
        have hr : 0 < r := ha_pos (m + 1)
        have hfac := tmt D S r r hr hr x
        have hD5 : bEY D Ω (Nat.pos_of_ne_zero (NeZero.ne n))
            S.isOpen S.isCompact_closure r.toNNReal
            (aOk (av1 D S 0 r hr) x) = 0 := by
          have hsum : r + r = a m := (hsplit m).symm
          have hh : aOk (av1 D S 0 (r + r) (add_pos hr hr)) x = 0 := by
            simpa only [hsum] using ihm
          exact hfac.symm.trans hh
        apply Poincare.Analysis.Dirichlet.Spectral.tmv
          (aWc D Ω (Nat.pos_of_ne_zero (NeZero.ne n)) S.isOpen S.isCompact_closure)
          (fGE D Ω (Nat.pos_of_ne_zero (NeZero.ne n)) S.isOpen S.isCompact_closure)
          r.toNNReal
        simpa only [bEY, map_zero] using hD5
  obtain ⟨b, -, hb⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 n) x).mem_iff.mp
      (S.isOpen.mem_nhds hx)
  let φ : aep D Ω :=
    ⟨b, b.contMDiff, b.hasCompactSupport, hb⟩
  have hφx : φ x = 1 := b.eq_one
  have hlim := n8I D S
    (φ := (φ : M → ℝ)) φ.smooth.continuous.continuousOn x hx
  have hpow : Tendsto (fun m : ℕ => ((1 / 2 : ℝ) ^ m)) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have ha0 : Tendsto a atTop (𝓝 0) := by
    have hc := hpow.const_mul (t / 2)
    convert hc using 1
    · ext m
      dsimp [a]
      rw [pow_succ, div_pow, one_pow]
      field_simp
    · simp
  have ha : Tendsto a atTop (𝓝[Ioi (0 : ℝ)] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha0,
      Filter.Eventually.of_forall (fun m => ha_pos m)⟩
  have hz : ∀ m, (∫ y in Ω, aC1 D S (a m) x y * φ y
      ∂g.e6) = 0 := by
    intro m
    simp only [cfb D S (ha_pos m)]
    rw [fbS D S (a m) (ha_pos m) x φ]
    rw [← cGS (av1 D S 0 (a m) (ha_pos m)) x
      (toDomainL2 D Ω (φ : aeI D Ω))]
    rw [hrow m, inner_zero_left]
  have hzero : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 (φ x)) := by
    apply hlim.comp ha |>.congr'
    filter_upwards [] with m
    exact hz m
  have : (0 : ℝ) = φ x := tendsto_nhds_unique tendsto_const_nhds hzero
  linarith [hφx]
private theorem tmw (t₀ : ℝ) (ht₀ : 0 < t₀)
    (x y : M) :
    AnalyticAt ℝ (fun t : ℝ => aC1 D S t x y) t₀ := by
  let a : ℝ := t₀ / 4
  have ha : 0 < a := by dsimp [a]; linarith
  let q₀ : ℝ := t₀ - 2 * a
  have hq₀ : 0 < q₀ := by dsimp [q₀, a]; linarith
  let v := aOk (av1 D S 0 a ha) y
  let L : Lp ℝ 2 (g.e6.restrict Ω) →L[ℝ] ℝ :=
    (BoundedContinuousFunction.evalCLM ℝ x).comp
      (av1 D S 0 a ha)
  have hspec : AnalyticOnNhd ℝ
      (fun q : ℝ => a2F D Ω (Nat.pos_of_ne_zero (NeZero.ne n))
        S.isOpen S.isCompact_closure 0 q v) (Ioi 0) := by
    have h := Poincare.Analysis.Dirichlet.Spectral.tmx
      (aWc D Ω (Nat.pos_of_ne_zero (NeZero.ne n)) S.isOpen S.isCompact_closure)
      (fGE D Ω (Nat.pos_of_ne_zero (NeZero.ne n)) S.isOpen S.isCompact_closure)
    have h' := (ContinuousLinearMap.apply ℝ
      (Lp ℝ 2 (g.e6.restrict Ω)) v).comp_analyticOnNhd h
    simpa only [Function.comp_def, ContinuousLinearMap.apply_apply, a2F] using h'
  have hq : AnalyticAt ℝ
      (fun t : ℝ => L (a2F D Ω (Nat.pos_of_ne_zero (NeZero.ne n))
        S.isOpen S.isCompact_closure 0 (t - 2 * a) v)) t₀ := by
    have hL : AnalyticAt ℝ
        (fun q : ℝ => L (a2F D Ω (Nat.pos_of_ne_zero (NeZero.ne n))
          S.isOpen S.isCompact_closure 0 q v)) (t₀ - 2 * a) := by
      simpa only [Function.comp_def] using
        ((L.comp_analyticOnNhd hspec) (t₀ - 2 * a) (by simpa [q₀] using hq₀))
    have hsub : AnalyticAt ℝ (fun t : ℝ => t - 2 * a) t₀ :=
      analyticAt_id.sub (analyticAt_const)
    have hh := AnalyticAt.comp (g := fun q : ℝ =>
      L (a2F D Ω (Nat.pos_of_ne_zero (NeZero.ne n))
        S.isOpen S.isCompact_closure 0 q v))
      (f := fun t : ℝ => t - 2 * a) hL hsub
    simpa only [Function.comp_def] using hh
  apply hq.congr
  filter_upwards [isOpen_Ioi.mem_nhds (show t₀ / 2 < t₀ by linarith [ht₀])] with t ht
  have ht' : t₀ / 2 < t := ht
  have htpos : 0 < t := lt_trans (by linarith [ht₀]) ht'
  have hqpos : 0 < t - 2 * a := by
    dsimp [a]
    linarith [ht']
  have hsa : 0 < t - a := by dsimp [a]; linarith [ht']
  have hsum₁ : (t - a) + a = t := by ring
  have hsum₂ : a + (t - 2 * a) = t - a := by ring
  calc
    L (a2F D Ω (Nat.pos_of_ne_zero (NeZero.ne n))
        S.isOpen S.isCompact_closure 0 (t - 2 * a) v) =
        av1 D S 0 (t - a) hsa
          (aOk (av1 D S 0 a ha) y) x := by
      have hcomp := fGF D S 0 a (t - 2 * a) ha hqpos
      have hcomp' : av1 D S 0 (t - a) hsa =
          av1 D S 0 a ha ∘SL
            bEY D Ω (Nat.pos_of_ne_zero (NeZero.ne n))
              S.isOpen S.isCompact_closure (t - 2 * a).toNNReal := by
        simpa only [hsum₂] using hcomp
      dsimp [L, v]
      rw [d4K D Ω
        (Nat.pos_of_ne_zero (NeZero.ne n)) S.isOpen S.isCompact_closure hqpos]
      simpa only [L, v, ContinuousLinearMap.comp_apply, Function.comp_apply,
        BoundedContinuousFunction.evalCLM_apply] using
        congrArg (fun A => A (aOk (av1 D S 0 a ha) y) x)
          hcomp'.symm
    _ = aEs D S t htpos x y := by
      simpa only [hsum₁] using
        (n8K D S (t - a) a hsa ha x y).symm
    _ = aC1 D S t x y :=
      (cfb D S htpos x y).symm
private theorem tmy (s t : ℝ) (hs : 0 < s) (hst : s < t)
    (x y : M) (hy : y ∈ Ω)
    (hzero : aEs D S t (by linarith) x y = 0) :
    aEs D S s hs x y = 0 := by
  let r : ℝ := t - s
  have hr : 0 < r := sub_pos.mpr hst
  have d4O := kTa D S s r hs hr x y
  have hzero' : aEs D S (s + r) (add_pos hs hr) x y = 0 := by
    convert hzero using 1 <;> simp [r]
  have hzint : (∫ z, aEs D S s hs x z *
      aEs D S r hr z y ∂(g.e6.restrict Ω)) = 0 := by
    rw [← d4O.2]
    exact hzero'
  have hnonneg : 0 ≤ᵐ[g.e6.restrict Ω]
      (fun z => aEs D S s hs x z * aEs D S r hr z y) :=
    Filter.Eventually.of_forall (fun z => mul_nonneg
      (dN6 D S s hs x z)
      (dN6 D S r hr z y))
  have kTg := (integral_eq_zero_iff_of_nonneg_ae hnonneg d4O.1).mp hzint
  have hcont : Qc (fun z => aEs D S s hs x z *
      aEs D S r hr z y) Ω := by
    have h1 : Qj (fun z : M => aEs D S s hs x z) := by
      simpa only [Function.comp_def, id_eq] using
        (d4N D S s hs).comp
          (continuous_const.prodMk (continuous_id : Qj (id : M → M)))
    have h2 : Qj (fun z : M => aEs D S r hr z y) := by
      simpa only [Function.comp_def, id_eq] using
        (d4N D S r hr).comp
          ((continuous_id : Qj (id : M → M)).prodMk continuous_const)
    exact (h1.mul h2).continuousOn
  let : g.e6.IsOpenPosMeasure := b9a
  have heq := Measure.eqOn_open_of_ae_eq kTg S.isOpen hcont continuousOn_const
  have a0u := heq hy
  have hdiag : 0 < aEs D S r hr y y :=
    kTf D S r hr y hy
  rcases mul_eq_zero.mp a0u with hxy | tmz
  · exact hxy
  · exact False.elim ((ne_of_gt hdiag) tmz)
private theorem tmA (t : ℝ) (ht : 0 < t)
    (x y : M) (hy : y ∈ Ω)
    (hzero : aEs D S t ht x y = 0) :
    ∀ s (hs : 0 < s), aEs D S s hs x y = 0 := by
  have aVy : AnalyticOnNhd ℝ (fun s : ℝ => aC1 D S s x y) (Ioi 0) := by
    intro s hs
    exact tmw D S s hs x y
  have hmid : 0 < t / 2 := half_pos ht
  have hlocal : (Ioo (t / 4) (3 * t / 4) : Set ℝ) ∈ 𝓝 (t / 2) := by
    apply isOpen_Ioo.mem_nhds
    constructor <;> linarith [ht]
  have tmB : (fun s : ℝ => aC1 D S s x y) =ᶠ[𝓝 (t / 2)] 0 := by
    filter_upwards [hlocal] with s hs
    have agR : 0 < s := by linarith [hs.1]
    have hst : s < t := by linarith [hs.2]
    have hz := tmy D S s t agR hst x y hy hzero
    simpa only [cfb D S agR, Pi.zero_apply] using hz
  have hall := aVy.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_Ioi (show t / 2 ∈ Ioi (0 : ℝ) by exact hmid) tmB
  intro s hs
  have jm4 := hall (show s ∈ Ioi (0 : ℝ) by exact hs)
  simpa only [cfb D S hs, Pi.zero_apply] using jm4
private theorem tmC (t : ℝ) (ht : 0 < t)
    (x y z : M) (hx : x ∈ Ω) (hy : y ∈ Ω) (hz : z ∈ Ω)
    (hxy : 0 < aEs D S t ht x y)
    (hyz : 0 < aEs D S t ht y z) :
    0 < aEs D S t ht x z := by
  by_contra hnot
  have fGJ : aEs D S t ht x z = 0 := by
    exact le_antisymm (le_of_not_gt hnot)
      (dN6 D S t ht x z)
  have tmD := tmA D S t ht x z hz fGJ
  have tmE : aEs D S (t + t) (add_pos ht ht) x z = 0 :=
    tmD (t + t) (add_pos ht ht)
  have d4O := kTa D S t t ht ht x z
  have hzint : (∫ w, aEs D S t ht x w *
      aEs D S t ht w z ∂(g.e6.restrict Ω)) = 0 := by
    rw [← d4O.2]
    exact tmE
  have hnonneg : 0 ≤ᵐ[g.e6.restrict Ω]
      (fun w => aEs D S t ht x w * aEs D S t ht w z) :=
    Filter.Eventually.of_forall (fun w => mul_nonneg
      (dN6 D S t ht x w)
      (dN6 D S t ht w z))
  have kTg := (integral_eq_zero_iff_of_nonneg_ae hnonneg d4O.1).mp hzint
  have hcont : Qc (fun w => aEs D S t ht x w *
      aEs D S t ht w z) Ω := by
    have h1 : Qj (fun w : M => aEs D S t ht x w) := by
      simpa only [Function.comp_def, id_eq] using
        (d4N D S t ht).comp
          (continuous_const.prodMk (continuous_id : Qj (id : M → M)))
    have h2 : Qj (fun w : M => aEs D S t ht w z) := by
      simpa only [Function.comp_def, id_eq] using
        (d4N D S t ht).comp
          ((continuous_id : Qj (id : M → M)).prodMk continuous_const)
    exact (h1.mul h2).continuousOn
  let : g.e6.IsOpenPosMeasure := b9a
  have heq := Measure.eqOn_open_of_ae_eq kTg S.isOpen hcont continuousOn_const
  have a0u := heq hy
  have hmul : aEs D S t ht x y *
      aEs D S t ht y z = 0 := a0u
  rcases mul_eq_zero.mp hmul with hxy0 | tmF
  · exact (ne_of_gt hxy) hxy0
  · exact (ne_of_gt hyz) tmF
theorem tmh (t : ℝ) (ht : 0 < t)
    (x y : M) (hx : x ∈ Ω) (hy : y ∈ Ω) :
    0 < aEs D S t ht x y := by
  let A : Set Ω := {q | 0 < aEs D S t ht x q.1}
  have hAopen : IsOpen A := by
    have hcont : Qj (fun q : Ω => aEs D S t ht x q.1) := by
      simpa only [Function.comp_def, id_eq] using
        ((d4N D S t ht).comp
          (continuous_const.prodMk (continuous_subtype_val : Qj (fun q : Ω => (q : M)))))
    exact isOpen_lt continuous_const hcont
  have cy4 : IsClosed A := by
    rw [← isOpen_compl_iff]
    rw [isOpen_iff_forall_mem_open]
    intro q hq
    let U : Set Ω := {w | 0 < aEs D S t ht q.1 w.1}
    refine ⟨U, ?_, ?_, ?_⟩
    · intro w hw hAw
      have hqx : 0 < aEs D S t ht q.1 w.1 := hw
      have hxy : 0 < aEs D S t ht x w.1 := hAw
      have hqw : 0 < aEs D S t ht w.1 q.1 := by
        simpa only [jm0 D S t ht q.1 w.1] using hqx
      have adx := tmC D S t ht x w.1 q.1 hx w.2 q.2 hxy hqw
      have bEZ : ¬ 0 < aEs D S t ht x q.1 := by
        change ¬ 0 < aEs D S t ht x q.1 at hq
        exact hq
      exact bEZ adx
    · have hcont : Qj (fun w : Ω => aEs D S t ht q.1 w.1) := by
        simpa only [Function.comp_def, id_eq] using
          ((d4N D S t ht).comp
            (continuous_const.prodMk (continuous_subtype_val : Qj (fun w : Ω => (w : M)))))
      exact isOpen_lt continuous_const hcont
    · exact kTf D S t ht q.1 q.2
  letI : Qq Ω := isPreconnected_iff_preconnectedSpace.mp S.isConnected.isPreconnected
  have aH8 : A = Set.univ := IsClopen.eq_univ ⟨cy4, hAopen⟩
    ⟨⟨x, hx⟩, kTf D S t ht x hx⟩
  have hyA : (⟨y, hy⟩ : Ω) ∈ A := by rw [aH8]; trivial
  exact hyA
end PoincareMT.aO.Dirichlet
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set MeasureTheory
open scoped Manifold ContDiff
universe u
namespace PoincareMT.RiemannianMetric
theorem tkH
    (n : ℕ) (κ C : ℝ) (hn : 0 < n) (hκ : 0 ≤ κ) (hC : 0 ≤ C) :
    ∃ A : ℝ, 1 ≤ A ∧
      ∀ (M : Type u) [Qb M] [T3Space M]
        [Qp M] [BorelSpace M]
        [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
        [Qq M] (g : RiemannianMetric n M), mC g →
        ∀ D : aO g,
          (∀ x (v : Qf (𝓡 n) x),
            -(((n : ℝ) - 1) * κ) * g.inner x v v ≤ D.e4 x v v) →
          ∀ H : ℝ → M → M → ℝ,
            (∀ t, 0 < t → Measurable (fun p : M × M => H t p.1 p.2)) →
            (∀ t, 0 < t → ∀ x y, 0 ≤ H t x y) →
            (∀ t, 0 < t → ∀ x y, H t x y = H t y x) →
            (∀ t, 0 < t → ∀ x, Integrable (H t x) g.e6) →
            (∀ t, 0 < t → ∀ x, (∫ y, H t x y ∂g.e6) ≤ 1) →
            (∀ a b, 0 < a → a < b → ∀ x z y,
              H a x y ≤ H b z y * Real.exp (2 * (n : ℝ) * Real.log (b / a) +
                C * (b - a) + (g.edist x z).toReal ^ 2 / (2 * (b - a)))) →
            (∀ t, 0 < t → ∀ x y,
              (∫ z in g.ball x (Real.sqrt t), ∫ w in g.ball y (Real.sqrt t),
                H (3 * t) z w ∂g.e6 ∂g.e6) ≤
              Real.sqrt (g.e6.real (g.ball x (Real.sqrt t))) *
                Real.sqrt (g.e6.real (g.ball y (Real.sqrt t))) *
                  Real.exp (-(max ((g.edist x y).toReal - 2 * Real.sqrt t) 0) ^ 2 /
                    (48 * t))) →
            ∀ t, 0 < t → t ≤ 1 → ∀ x y,
              H t x y ≤ A / g.e6.real (g.ball x (Real.sqrt t)) *
                Real.exp (-(g.edist x y).toReal ^ 2 / (192 * t)) := by
  let B : ℝ := (n - 1 : ℕ) * Real.sqrt κ
  let A0 := Real.exp (2 * (n : ℝ) * Real.log 3 + 2 * C + 13 / 12)
  obtain ⟨A, hA, hnorm⟩ := tkI.{u} n 1 B 96 A0
    (by norm_num) (by dsimp [B]; positivity) (by norm_num) (Real.exp_pos _)
  refine ⟨max 1 A, le_max_left _ _, ?_⟩
  intro M _ _ _ _ _ _ _ g hc D m5 H hmeas hnonneg hsymm hrow al5 hH hI t ht ht1 x y
  have ahJ : ∀ p : M, ∀ r > 0, 0 < g.e6 (g.ball p r) ∧
      g.e6 (g.ball p r) < ⊤ :=
    fun p r hr => ⟨g.d4J p hr, g.cF4 hc p r⟩
  have hgrowth : ∀ p : M, ∀ r R : ℝ, 0 < r → r ≤ R →
      g.e6.real (g.ball p R) ≤ 1 * (R / r) ^ n * Real.exp (B * R) *
        g.e6.real (g.ball p r) := by
    intro p r R hr hrR
    simpa only [one_mul, B, mul_assoc] using
      g.kSv D hn hc hκ m5 p hr hrR
  have hx := ENNReal.toReal_pos (ahJ x _ (Real.sqrt_pos.mpr ht)).1.ne'
    (ahJ x _ (Real.sqrt_pos.mpr ht)).2.ne
  have hy := ENNReal.toReal_pos (ahJ y _ (Real.sqrt_pos.mpr ht)).1.ne'
    (ahJ y _ (Real.sqrt_pos.mpr ht)).2.ne
  have havg := (aO.tkJ hc
    hmeas hnonneg hsymm hrow al5 hH ht x y).2
  have tkK := aO.tkL n
    ENNReal.toReal_nonneg ht ht1 hx hy hC havg (hI t ht x y)
  have n8o := hnorm M g ahJ hgrowth t ht ht1 x y (H t x y) tkK
  norm_num only [show (2 : ℝ) * 96 = 192 by norm_num] at n8o
  exact n8o.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (le_max_right 1 A) hx.le) (Real.exp_pos _).le)
end PoincareMT.RiemannianMetric
end
section
set_option backward.isDefEq.respectTransparency true
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qp M] [BorelSpace M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Qq M]
theorem thP
    (g : RiemannianMetric n M) (D : aO g)
    (hn : 1 ≤ n) (hcomplete : mC g) {K : ℝ} (hK : 0 ≤ K)
    (hsec : ∀ x v w, |D.oH x v w| ≤ K) (O : M) :
    ∃ V c : ℝ, 0 ≤ V ∧ ∀ R : ℝ, 1 ≤ R →
      (g.e6 {x | (g.edist O x).toReal ≤ R}).toReal ≤
        V * Real.exp (c * R) := by
  let B : ℝ := (n - 1 : ℕ) * Real.sqrt K
  refine ⟨2 ^ n * g.e6.real (g.ball O 1), (n : ℝ) + 2 * B,
    mul_nonneg (by positivity) ENNReal.toReal_nonneg, ?_⟩
  intro R hR
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have m5 : ∀ x v, -(((n : ℝ) - 1) * K) * g.inner x v v ≤ D.e4 x v v := by
    intro x v
    simpa only [neg_mul] using
      D.eHL x K (hsec x) v
  have hgrowth := g.kSv D hn hcomplete hK m5 O
    (r := 1) (R := 2 * R) zero_lt_one (by linarith)
  have hsub : {x | (g.edist O x).toReal ≤ R} ⊆ g.ball O (2 * R) := by
    intro x hx
    change g.edist O x < ENNReal.ofReal (2 * R)
    rw [ENNReal.lt_ofReal_iff_toReal_lt (g.edist_ne_top O x)]
    exact lt_of_le_of_lt hx (by linarith)
  have aE4 : (g.e6 {x | (g.edist O x).toReal ≤ R}).toReal ≤
      g.e6.real (g.ball O (2 * R)) :=
    ENNReal.toReal_mono (g.cF4 hcomplete O (2 * R)).ne
      (measure_mono hsub)
  have hpow : R ^ n ≤ Real.exp ((n : ℝ) * R) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ hR0.le (le_trans (by linarith : R ≤ R + 1)
      (Real.add_one_le_exp R)) n
  calc
    _ ≤ g.e6.real (g.ball O (2 * R)) := aE4
    _ ≤ (2 * R) ^ n * Real.exp (B * (2 * R)) *
        g.e6.real (g.ball O 1) := by
      simpa only [div_one, B, mul_assoc] using hgrowth
    _ ≤ (2 ^ n * Real.exp ((n : ℝ) * R)) * Real.exp (B * (2 * R)) *
        g.e6.real (g.ball O 1) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow (by positivity)) (Real.exp_pos _).le)
        ENNReal.toReal_nonneg
    _ = _ := by
      rw [show ((n : ℝ) + 2 * B) * R = (n : ℝ) * R + B * (2 * R) by ring,
        Real.exp_add]
      ring
end PoincareMT.RiemannianMetric
end
section
open Set Filter MeasureTheory Metric
open scoped Manifold ContDiff Topology ENNReal
open Poincare.Analysis.Sobolev Poincare.Analysis.Sobolev.Weak
open Poincare.Analysis.Elliptic.aXR
noncomputable section
namespace PoincareMT.q6
namespace aRJ
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {b : M} {alpha : ℝ}
  {u : aW → Qa ℝ (Fin n)}
  {V : Fin 2 → aW → Qa ℝ (Fin n)} {center : aW} {R : ℝ}
set_option maxHeartbeats 800000 in
theorem kNb (S : aRJ g b alpha u V center R)
    (ha : 1 ≤ alpha) :
    ∃ rho nu B : ℝ, 0 < rho ∧ rho < R ∧ 0 < nu ∧ 0 < B ∧
      ∀ (k : Fin 2) (h : ℝ), h ≠ 0 → ∀ x : aW,
      x ∈ closedBall center rho → x + h • EuclideanSpace.single k 1 ∈ closedBall center rho →
      ∀ (xi : ℝ) (dx : Fin 2 → ℝ),
      let H := (1 + ‖(V 0 (x + h • EuclideanSpace.single k 1),
        V 1 (x + h • EuclideanSpace.single k 1))‖ ^ 2) ^ alpha +
          (1 + ‖(V 0 x, V 1 x)‖ ^ 2) ^ alpha
      let W := (1 + ‖(V 0 (x + h • EuclideanSpace.single k 1),
        V 1 (x + h • EuclideanSpace.single k 1))‖ ^ 2) ^ (alpha - 1) +
          (1 + ‖(V 0 x, V 1 x)‖ ^ 2) ^ (alpha - 1)
      nu * (W * ∑ a : Fin n, ∑ i : Fin 2,
        (xi * oI k h (fun z => V i z a) x) ^ 2) ≤
      (∑ a : Fin n, ∑ i : Fin 2, oI k h (S.asX a i) x *
        (xi ^ 2 * oI k h (fun z => V i z a) x +
          2 * xi * dx i * oI k h (fun z => u z a) x)) -
      (∑ a : Fin n, oI k h (S.bHV a) x *
        (xi ^ 2 * oI k h (fun z => u z a) x)) +
      B * ((H * xi ^ 2 + ∑ a : Fin n, H * (xi * oI k h (fun z => u z a) x) ^ 2) +
        W * ∑ a : Fin n, ∑ i : Fin 2, (dx i * oI k h (fun z => u z a) x) ^ 2) := by
  obtain ⟨radius, nu, C, hrad, hnu, hC, _, cri, hb⟩ := S.sTf ha
  obtain ⟨rho, jD, atx, gnu⟩ := cri 1 zero_lt_one
  let B := 8 * C ^ 2 / nu + 3 * C
  have hB : 0 < B := by dsimp [B]; positivity
  have hbase (x : aW) (hx : x ∈ closedBall center rho) :
      (x, u x) ∈ closedBall center R ×ˢ closedBall (u center) radius :=
    ⟨closedBall_subset_closedBall atx.le hx, ball_subset_closedBall
      (ball_subset_ball ((min_le_right _ _).trans (half_le_self hrad.le)) (gnu hx))⟩
  refine ⟨rho, nu / 4, B, jD, atx, by positivity, hB, ?_⟩
  intro k h hh x hx hy xi dx
  let y := x + h • EuclideanSpace.single k (1 : ℝ)
  let d (i : Fin 2) := h⁻¹ • (V i y - V i x)
  let w := h⁻¹ • (u y - u x)
  let H := (1 + ‖(V 0 y, V 1 y)‖ ^ 2) ^ alpha + (1 + ‖(V 0 x, V 1 x)‖ ^ 2) ^ alpha
  let W := (1 + ‖(V 0 y, V 1 y)‖ ^ 2) ^ (alpha - 1) +
    (1 + ‖(V 0 x, V 1 x)‖ ^ 2) ^ (alpha - 1)
  let L := h⁻¹ • (aZp g b alpha (y, u y) (V 0 y, V 1 y) -
    aZp g b alpha (x, u x) (V 0 x, V 1 x))
  let Z := h⁻¹ • (bsB g b alpha (y, u y) (V 0 y, V 1 y) -
    bsB g b alpha (x, u x) (V 0 x, V 1 x))
  have hxy : ‖y - x‖ = |h| := by simp [y, norm_smul]
  have huw : u y - u x = h • w := by simp [w, smul_smul, hh]
  have hdist : ‖(y, u y) - (x, u x)‖ ≤ |h| * (1 + ‖w‖) := by
    rw [Prod.norm_def]
    change max ‖y - x‖ ‖u y - u x‖ ≤ _
    rw [hxy, huw, norm_smul, Real.norm_eq_abs]
    exact max_le (by nlinarith [mul_nonneg (abs_nonneg h) (norm_nonneg w)])
      (by nlinarith [abs_nonneg h])
  obtain ⟨hW, hH, hmono, hP, hA, hZ, hD⟩ :=
    hb (x, u x) (hbase x hx) (y, u y) (hbase y hy) (V 0 y, V 1 y) (V 0 x, V 1 x)
      w h hh hdist
  have hp := nWH _ _ _ _ (d 0, d 1) (dx 0 • w, dx 1 • w) w
    (xi := xi) hnu hC.le hW hH hmono hP hA hZ hD
  have hpair :
      h⁻¹ • (aZp g b alpha (y, u y) (V 0 y, V 1 y) -
        aZp g b alpha (y, u y) (V 0 x, V 1 x)) +
      h⁻¹ • (aZp g b alpha (y, u y) (V 0 x, V 1 x) -
        aZp g b alpha (x, u x) (V 0 x, V 1 x)) = L := by
    rw [← smul_add]
    congr 1
    abel
  have hsource :
      h⁻¹ • (bsB g b alpha (y, u y) (V 0 y, V 1 y) -
        bsB g b alpha (y, u y) (V 0 x, V 1 x)) +
      h⁻¹ • (bsB g b alpha (y, u y) (V 0 x, V 1 x) -
        bsB g b alpha (x, u x) (V 0 x, V 1 x)) = Z := by
    rw [← smul_add]
    congr 1
    abel
  rw [hpair, hsource] at hp
  have hcol := nWp L Z d w dx
    (nu := nu / 2) (H := H) (W := W) (C := B) (xi := xi)
    (by positivity) hB.le hW hp
  have hd (i : Fin 2) (a : Fin n) : d i a = oI k h (fun z => V i z a) x := by
    simp only [d, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply,
      a3Y k hh, div_eq_mul_inv, y]
    ring
  have hw (a : Fin n) : w a = oI k h (fun z => u z a) x := by
    simp only [w, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply,
      a3Y k hh, div_eq_mul_inv, y]
    ring
  have aqc (z : aW) (a : Fin n) (i : Fin 2) :
      aZp g b alpha (z, u z) (V 0 z, V 1 z) (aVq a i) =
        S.asX a i z := by
    rw [S.jiB]
    fin_cases i <;> simp [aVq, PiLp.single_apply]
  have hsrc (z : aW) (a : Fin n) :
      bsB g b alpha (z, u z) (V 0 z, V 1 z) (EuclideanSpace.single a 1) =
        S.bHV a z := by
    rw [S.kM6]
    simp [PiLp.single_apply]
  have hL (a : Fin n) (i : Fin 2) : L (aVq a i) = oI k h (S.asX a i) x := by
    simp only [L, smul_apply, smul_eq_mul, sub_apply, aqc,
      a3Y k hh, div_eq_mul_inv, y]
    ring
  have hS (a : Fin n) : Z (EuclideanSpace.single a 1) = oI k h (S.bHV a) x := by
    simp only [Z, smul_apply, smul_eq_mul, sub_apply, hsrc,
      a3Y k hh, div_eq_mul_inv, y]
    ring
  simp only [hd, hw, hL, hS, H, W, y] at hcol
  convert hcol using 1
  ring
set_option maxHeartbeats 1400000 in
theorem kNc (S : aRJ g b alpha u V center R)
    (ha : 1 ≤ alpha) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧
      ∃ D : Fin 2 → aW → Qa ℝ (Fin n),
        (∀ i, MemLp (D i) 2 volume) ∧ (∀ i, EqOn (D i) (V i) (ball center r)) ∧
        ∃ h0 : ℝ, 0 < h0 ∧ ∃ C : ℝ, ∀ (a : Fin n) (k : Fin 2) (h : ℝ),
          h ≠ 0 → |h| ≤ h0 →
          (∫ x in ball center r, ∑ i : Fin 2,
            (oI k h (fun y => D i y a) x) ^ 2) ≤ C := by
  classical
  let pp := ENNReal.ofReal (2 * alpha)
  let qq := ENNReal.ofReal (2 * alpha / (2 * alpha - 1))
  let aa := ENNReal.ofReal alpha
  let rr := aa / ENNReal.ofReal (alpha - 1)
  have ha0 : 0 < alpha := by linarith
  have hp0 : 0 < 2 * alpha := by positivity
  have hd0 : 0 < 2 * alpha - 1 := by linarith
  have h2p : (2 : ℝ≥0∞) ≤ pp := by
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal (by linarith : 2 ≤ 2 * alpha)
  have hpp : 1 ≤ pp := (by norm_num : (1 : ℝ≥0∞) ≤ 2).trans h2p
  let : ENNReal.HolderConjugate qq pp := ENNReal.HolderTriple.of_toReal (by
    simp only [qq, pp, ENNReal.toReal_one, ENNReal.toReal_ofReal hp0.le,
      ENNReal.toReal_ofReal (div_pos hp0 hd0).le]
    exact ⟨by field_simp; ring, div_pos hp0 hd0, hp0⟩)
  let : ENNReal.HolderTriple pp pp aa := ENNReal.HolderTriple.of_toReal (by
    simp only [pp, aa, ENNReal.toReal_ofReal ha0.le, ENNReal.toReal_ofReal hp0.le]
    exact ⟨by field_simp; ring, hp0, hp0⟩)
  let : ENNReal.HolderConjugate rr aa := by
    by_cases he : alpha = 1
    · subst alpha
      simp only [rr, aa, sub_self, ENNReal.ofReal_zero, ENNReal.ofReal_one,
        ENNReal.div_zero, ne_eq, one_ne_zero, not_false_eq_true]
      infer_instance
    · have hd : 0 < alpha - 1 := sub_pos.mpr (lt_of_le_of_ne ha (Ne.symm he))
      have ht : rr = ENNReal.ofReal (alpha / (alpha - 1)) :=
        (ENNReal.ofReal_div_of_pos hd).symm
      apply ENNReal.HolderTriple.of_toReal
      simp only [ht, aa, ENNReal.toReal_one,
        ENNReal.toReal_ofReal (div_pos ha0 hd).le, ENNReal.toReal_ofReal ha0.le]
      exact ⟨by field_simp; ring, div_pos ha0 hd, ha0⟩
  let : Fact (1 ≤ rr) := ⟨ENNReal.HolderConjugate.one_le rr aa⟩
  let : Fact (1 ≤ aa) := ⟨by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal ha⟩
  obtain ⟨aWb, nu, B, cOX, aeYF, hnu, hB, hpoint⟩ := S.kNb ha
  let kappa := nu / (4 * B)
  have aaS : 0 < kappa := by dsimp [kappa]; positivity
  have cQ : 2 * B * kappa ≤ nu / 2 := by
    dsimp only [kappa]
    field_simp
    nlinarith
  obtain ⟨sigma, oO, dxW, aQh⟩ := S.kNa ha aaS
  let rho := min aWb sigma
  have jD : 0 < rho := lt_min cOX oO
  have atx : rho < R := (min_le_right _ _).trans_lt dxW
  let O := ball center (rho / 2)
  let H := (ball center sigma).indicator (fun x => (1 + ‖(V 0 x, V 1 x)‖ ^ 2) ^ alpha)
  let W := (ball center sigma).indicator (fun x => (1 + ‖(V 0 x, V 1 x)‖ ^ 2) ^ (alpha - 1))
  let F (a : Fin n) (i : Fin 2) := (ball center sigma).indicator (S.asX a i)
  let source (a : Fin n) := (ball center sigma).indicator (S.bHV a)
  obtain ⟨oF, _, cyv, _, alb, j8⟩ := jiE
    (by linarith : 1 < 2 * alpha) dxW S.a8N
    S.bHT S.bgN S.aUg
  let U (a : Fin n) (x : aW) := oF x * (u x a - u center a)
  let DU (a : Fin n) (i : Fin 2) (x : aW) := oF x * V i x a +
    fderiv ℝ oF x (EuclideanSpace.single i 1) * (u x a - u center a)
  have hU (a : Fin n) (x : aW) (hx : x ∈ ball center sigma) :
      U a x = u x a - u center a := by simp only [U, (alb x hx).1, one_mul]
  have hDU (a : Fin n) (i : Fin 2) (x : aW) (hx : x ∈ ball center sigma) :
      DU a i x = V i x a := by
    simp only [DU, (alb x hx).1, (alb x hx).2, zero_apply, one_mul, zero_mul, add_zero]
  have sUc (a : Fin n) (i : Fin 2) : Qt (DU a i) :=
    cyv.mul_right.add (cyv.fderiv_apply (𝕜 := ℝ) _).mul_right
  have nWI (a : Fin n) (i : Fin 2) : MemLp (DU a i) 2 volume :=
    (((j8 a).2.2.2 i).1).mono_exponent_of_measure_support_ne_top
      (fun _ => image_eq_zero_of_notMem_tsupport) (sUc a i).measure_lt_top.ne h2p
  obtain ⟨fEI, axH⟩ := S.jiD ha
  have hF (a : Fin n) (i : Fin 2) : MemLp (F a i) qq volume :=
    (memLp_indicator_iff_restrict measurableSet_ball).mpr
      ((fEI a i).mono_measure (Measure.restrict_mono (ball_subset_ball dxW.le) le_rfl))
  have hsource (a : Fin n) : Integrable (source a) :=
    (integrable_indicator_iff measurableSet_ball).mpr
      ((axH a).mono_measure (Measure.restrict_mono (ball_subset_ball dxW.le) le_rfl))
  obtain ⟨g9U, kNo⟩ := S.nWm ha
  have hHI : Integrable H := (integrable_indicator_iff measurableSet_ball).mpr
    (kNo.mono_measure (Measure.restrict_mono (ball_subset_ball dxW.le) le_rfl))
  have dkp : MemLp W rr volume := (memLp_indicator_iff_restrict measurableSet_ball).mpr
    (g9U.mono_measure (Measure.restrict_mono (ball_subset_ball dxW.le) le_rfl))
  have hWI : Integrable W := hHI.mono' dkp.1 (Eventually.of_forall fun x => by
    by_cases hx : x ∈ ball center sigma
    · simp only [W, H, indicator_of_mem hx, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 1 + ‖(V 0 x, V 1 x)‖ ^ 2) _)]
      exact Real.rpow_le_rpow_of_exponent_le
        (by nlinarith [sq_nonneg ‖(V 0 x, V 1 x)‖]) (by linarith)
    · simp only [W, H, indicator_of_notMem hx, norm_zero, le_refl])
  have hH0 (x : aW) : 0 ≤ H x := indicator_nonneg (fun _ _ => by positivity) x
  have hW0 (x : aW) : 0 ≤ W x := indicator_nonneg (fun _ _ => by positivity) x
  have hp0 (phi : aW → ℝ) (hp : ContDiff ℝ ∞ phi) (hc : Qt phi)
      (hs : tsupport phi ⊆ ball center sigma) :
      (∫ x, H x * phi x ^ 2) ≤ kappa *
        ∫ x, W x * ∑ i : Fin 2, (fderiv ℝ phi x (EuclideanSpace.single i 1)) ^ 2 := by
    have hleft : (∫ x, H x * phi x ^ 2) =
        ∫ x in ball center sigma, (1 + ‖(V 0 x, V 1 x)‖ ^ 2) ^ alpha * phi x ^ 2 := by
      rw [← integral_indicator measurableSet_ball]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        dsimp only [H]
        by_cases hx : x ∈ ball center sigma <;> simp [hx]
    have hright : (∫ x, W x * ∑ i : Fin 2,
        (fderiv ℝ phi x (EuclideanSpace.single i 1)) ^ 2) =
        ∫ x in ball center sigma, (1 + ‖(V 0 x, V 1 x)‖ ^ 2) ^ (alpha - 1) *
          ∑ i : Fin 2, (fderiv ℝ phi x (EuclideanSpace.single i 1)) ^ 2 := by
      rw [← integral_indicator measurableSet_ball]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        dsimp only [W]
        by_cases hx : x ∈ ball center sigma <;> simp [hx]
    rw [hleft, hright]
    exact aQh phi hp hc hs
  obtain ⟨xi, hxi, c7U, g9N, g9O, fEC⟩ :=
    aOi.apg.bzR
      (isCompact_closedBall center (rho / 8)) isOpen_ball
      (closedBall_subset_ball (by linarith : rho / 8 < rho / 4))
  obtain ⟨C, hC⟩ := nWq
    (p := pp) (r := rr) (t := aa) (u := U) (du := DU) hpp ENNReal.ofReal_ne_top aaS.le
    (fun a => (j8 a).1) (fun a => (j8 a).2.1)
    (fun a i => ((j8 a).2.2.2 i).1) (fun a i => ((j8 a).2.2.2 i).2)
    hxi c7U (fun x => (abs_le.mpr ⟨by linarith [(g9N ⟨x, rfl⟩).1],
      (g9N ⟨x, rfl⟩).2⟩)) hHI hH0 dkp
  let D (i : Fin 2) (x : aW) : Qa ℝ (Fin n) := WithLp.toLp 2 (fun a => DU a i x)
  have hDi (i : Fin 2) : MemLp (D i) 2 volume := MemLp.of_eval_piLp (fun a => nWI a i)
  refine ⟨rho / 8, by positivity, by linarith, D, hDi, ?_, rho / 8, by positivity,
    (2 * B / nu) * C, ?_⟩
  · intro i x hx
    ext a
    exact hDU a i x (ball_subset_ball
      ((show rho / 8 ≤ rho by linarith).trans (min_le_right aWb sigma)) hx)
  intro a k h hh hhh
  let v := h • EuclideanSpace.single k (1 : ℝ)
  have hv : ‖v‖ = |h| := by simp [v, norm_smul]
  have hxy (x : aW) (hx : x ∈ O) :
      x ∈ ball center rho ∧ x + v ∈ ball center rho := by
    have hd := dist_triangle (x + v) x center
    have he : dist (x + v) x = ‖v‖ := by simp [dist_eq_norm]
    rw [he, hv] at hd
    exact ⟨ball_subset_ball (by linarith) hx,
      show dist (x + v) center < rho by change dist x center < rho / 2 at hx; linarith⟩
  have hxys (x : aW) (hx : x ∈ O) :
      x ∈ ball center sigma ∧ x + v ∈ ball center sigma :=
    ⟨ball_subset_ball (min_le_right aWb sigma) (hxy x hx).1,
      ball_subset_ball (min_le_right aWb sigma) (hxy x hx).2⟩
  let Hh := fun x => H x + H (x + v)
  let Wh := fun x => W x + W (x + v)
  have hHh : Integrable Hh := hHI.add
    ((measurePreserving_add_right volume v).integrable_comp_of_integrable hHI)
  have hWh : MemLp Wh rr volume := dkp.add (d3X k h dkp)
  have nWJ (x : aW) : 0 ≤ Wh x := add_nonneg (hW0 x) (hW0 _)
  have sUd (x : aW) (hx : x ∈ O) : 1 ≤ Wh x := by
    have hwx : 1 ≤ W x := by
      simp only [W, indicator_of_mem (hxys x hx).1]
      exact Real.one_le_rpow (by nlinarith [sq_nonneg ‖(V 0 x, V 1 x)‖]) (by linarith)
    exact hwx.trans (le_add_of_nonneg_right (hW0 _))
  have aoS (phi : aW → ℝ) (hp : ContDiff ℝ ∞ phi)
      (hc : Qt phi) (hs : tsupport phi ⊆ O) :
      (∫ x, Hh x * phi x ^ 2) ≤ kappa *
        ∫ x, Wh x * ∑ i : Fin 2, (fderiv ℝ phi x (EuclideanSpace.single i 1)) ^ 2 :=
    nWr hHI hWI hp0 v
      (by rw [hv]; linarith [min_le_right aWb sigma] : rho / 2 + ‖v‖ ≤ sigma) hp hc hs
  have hsupp : cthickening |h| (tsupport xi) ⊆ O := by
    apply (cthickening_subset_of_subset |h| fEC).trans
    rw [cthickening_ball (abs_nonneg h) (by positivity : 0 < rho / 4)]
    exact closedBall_subset_ball (by linarith)
  have fED : tsupport xi ⊆ O := fEC.trans (ball_subset_ball (by linarith))
  have hbound := nWs (p := pp) (q := qq) (r := rr) (t := aa)
    (F := F) (b := source) (u := U) (du := DU) (ξ := xi) (H := Hh) (W := Wh)
    hpp ENNReal.ofReal_ne_top (ENNReal.HolderConjugate.one_le qq pp) (O := O) isOpen_ball
    hnu hB.le aaS.le cQ hHh hWh nWJ hF hsource
    (fun a => (j8 a).1) (fun a i => ((j8 a).2.2.2 i).1)
    (fun a i => ((j8 a).2.2.2 i).2) hxi c7U fED
    (fun a phi hp hc hs => S.gnq ha dxW.le a hp hc
      (hs.trans (ball_subset_ball
        ((show rho / 2 ≤ rho by linarith).trans (min_le_right aWb sigma)))))
    aoS k hh hsupp (fun x => ?_)
  · have he := hC k h
    change (∫ x, Hh x * xi x ^ 2) + (1 + 2 * kappa) *
      (∫ x, Wh x * ∑ a : Fin n, ∑ i : Fin 2,
        (fderiv ℝ xi x (EuclideanSpace.single i 1) * oI k h (U a) x) ^ 2) ≤ C at he
    have ajC := hbound.trans (mul_le_mul_of_nonneg_left he (by positivity))
    have hI : Integrable (fun x => Wh x * ∑ a : Fin n, ∑ i : Fin 2,
        (xi x * oI k h (DU a i) x) ^ 2) := by
      simp_rw [Finset.mul_sum]
      apply integrable_finsetSum
      intro a _
      apply integrable_finsetSum
      intro i _
      have hp : MemLp (fun x => xi x * oI k h (DU a i) x) pp volume :=
        (cYw (((j8 a).2.2.2 i).1) k h).mul'
          (hxi.continuous.memLp_of_hasCompactSupport c7U : MemLp xi ⊤ volume)
      have hs : MemLp (fun x => (xi x * oI k h (DU a i) x) ^ 2) aa volume := by
        simpa only [pow_two] using hp.mul' hp
      exact memLp_one_iff_integrable.mp (hs.mul' hWh)
    have hIa : Integrable (fun x => ∑ i : Fin 2, (xi x * oI k h (DU a i) x) ^ 2) := by
      apply integrable_finsetSum
      intro i _
      have hp : MemLp (fun x => xi x * oI k h (DU a i) x) 2 volume :=
        (cYw (nWI a i) k h).mul'
          (hxi.continuous.memLp_of_hasCompactSupport c7U : MemLp xi ⊤ volume)
      simpa only [pow_two] using memLp_one_iff_integrable.mp (hp.mul' hp)
    calc
      _ = ∫ x in ball center (rho / 8), ∑ i : Fin 2, (xi x * oI k h (DU a i) x) ^ 2 := by
        apply setIntegral_congr_fun measurableSet_ball
        intro x hx
        simp only [g9O x (ball_subset_closedBall hx), one_mul]
        rfl
      _ ≤ ∫ x in ball center (rho / 8), Wh x *
          ∑ a : Fin n, ∑ i : Fin 2, (xi x * oI k h (DU a i) x) ^ 2 := by
        apply setIntegral_mono_on hIa.integrableOn hI.integrableOn measurableSet_ball
        intro x hx
        have hsum := Finset.single_le_sum
          (f := fun b : Fin n => ∑ i : Fin 2, (xi x * oI k h (DU b i) x) ^ 2)
          (fun b _ => Finset.sum_nonneg (fun i _ => sq_nonneg _)) (Finset.mem_univ a)
        exact hsum.trans (le_mul_of_one_le_left
          (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun i _ => sq_nonneg _)
          (sUd x (ball_subset_ball (by linarith : rho / 8 ≤ rho / 2) hx)))
      _ ≤ ∫ x, Wh x * ∑ a : Fin n, ∑ i : Fin 2, (xi x * oI k h (DU a i) x) ^ 2 :=
        setIntegral_le_integral hI (Eventually.of_forall fun x => mul_nonneg (nWJ x)
          (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun i _ => sq_nonneg _))
      _ ≤ _ := ajC
  · by_cases hx : x ∈ tsupport xi
    · have hxy' := hxys x (fED hx)
      dsimp only [v] at hxy'
      have hdx (a : Fin n) (i : Fin 2) :
          oI k h (DU a i) x = oI k h (fun y => V i y a) x := by
        simp only [a3Y k hh, hDU a i x hxy'.1, hDU a i _ hxy'.2]
      have hux (a : Fin n) : oI k h (U a) x = oI k h (fun y => u y a) x := by
        simp only [a3Y k hh, hU a x hxy'.1, hU a _ hxy'.2]
        ring
      have hfx (a : Fin n) (i : Fin 2) : oI k h (F a i) x =
          oI k h (S.asX a i) x := by
        simp only [a3Y k hh, F, indicator_of_mem hxy'.1, indicator_of_mem hxy'.2]
      have hbx (a : Fin n) : oI k h (source a) x = oI k h (S.bHV a) x := by
        simp only [a3Y k hh, source,
          indicator_of_mem hxy'.1, indicator_of_mem hxy'.2]
      have he := hpoint k h hh x
        (ball_subset_closedBall (ball_subset_ball (min_le_left aWb sigma) (hxy x (fED hx)).1))
        (ball_subset_closedBall (ball_subset_ball (min_le_left aWb sigma) (hxy x (fED hx)).2))
        (xi x) (fun i => fderiv ℝ xi x (EuclideanSpace.single i 1))
      dsimp only at he
      have sUe := add_comm ((1 + ‖(V 0 x, V 1 x)‖ ^ 2) ^ (alpha - 1))
        ((1 + ‖(V 0 (x + h • EuclideanSpace.single k 1),
          V 1 (x + h • EuclideanSpace.single k 1))‖ ^ 2) ^ (alpha - 1))
      have sUf := add_comm ((1 + ‖(V 0 x, V 1 x)‖ ^ 2) ^ alpha)
        ((1 + ‖(V 0 (x + h • EuclideanSpace.single k 1),
          V 1 (x + h • EuclideanSpace.single k 1))‖ ^ 2) ^ alpha)
      simp only [hdx, hux, hfx, hbx, Hh, Wh, H, W, v,
        indicator_of_mem hxy'.1, indicator_of_mem hxy'.2, sUe, sUf]
      exact he
    · have hz := image_eq_zero_of_notMem_tsupport hx
      have hd (i : Fin 2) : fderiv ℝ xi x (EuclideanSpace.single i 1) = 0 :=
        image_eq_zero_of_notMem_tsupport
          (f := fun y => fderiv ℝ xi y (EuclideanSpace.single i 1))
          (fun ht => hx (tsupport_fderiv_apply_subset ℝ _ ht))
      simp only [hz, hd, zero_mul, mul_zero, zero_pow (by decide : 2 ≠ 0),
        Finset.sum_const_zero, add_zero, sub_zero, le_refl]
end aRJ
theorem sT7
    {n : ℕ} {M : Type*} [Qb M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} {b : M} {alpha : ℝ}
    {u : aW → Qa ℝ (Fin n)}
    {V : Fin 2 → aW → Qa ℝ (Fin n)} {center : aW} {R : ℝ}
    (S : aRJ g b alpha u V center R) (ha : 1 ≤ alpha) :
    Nonempty (bB4 u V center R) := by
  obtain ⟨r, hr, hrR, D, hD, hDV, h0, hh0, C, hbound⟩ := S.kNc ha
  have hsub : ball center r ⊆ ball center R := ball_subset_ball hrR.le
  have hw (i : Fin 2) (a : Fin n) : aaK i (fun x => D i x a)
      (fun x => u x a) (ball center r) := by
    intro phi hp hc hs
    have he := (S.aUg i a).restrict isOpen_ball hsub phi hp hc hs
    rw [he]
    congr 1
    apply setIntegral_congr_fun measurableSet_ball
    intro x hx
    dsimp only
    rw [hDV i hx]
  let : IsFiniteMeasure (volume.restrict (ball center R)) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top⟩
  have hu2 : MemLp u 2 (volume.restrict (ball center R)) := S.bHT.mono_exponent (by
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal (by linarith : 2 ≤ 2 * alpha))
  obtain ⟨G⟩ := nWt hr le_rfl hh0
    (S.a8N.mono (closedBall_subset_closedBall hrR.le))
    (hu2.mono_measure (Measure.restrict_mono hsub le_rfl)) hD hw (fun _ _ => C) hbound
  have hGr : ball center G.radius ⊆ ball center r := ball_subset_ball G.bgR.le
  refine ⟨{
    radius := G.radius
    radius_pos := G.radius_pos
    bgR := G.bgR.trans hrR
    a8N := G.a8N
    bHT := G.bHT
    bgN := ?_
    aUg := fun i a => (S.aUg i a).restrict isOpen_ball (hGr.trans hsub)
    k8 := G.k8
    k8_memLp := G.k8_memLp
    dxU := ?_
  }⟩
  · intro q hq i
    apply (G.bgN q hq i).ae_eq
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact hDV i (hGr hx)
  · intro i j a phi hp hc hs
    have he := G.dxU i j a phi hp hc hs
    rw [← he]
    apply setIntegral_congr_fun measurableSet_ball
    intro x hx
    dsimp only
    rw [hDV i (hGr hx)]
end PoincareMT.q6
end
end
section
open Set Filter MeasureTheory Uniformity
open scoped Manifold ContDiff Topology Bundle BoundedContinuousFunction ENNReal
noncomputable section
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
section aun
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem sRL
    [T2Space M] [SecondCountableTopology M]
    (g : RiemannianMetric n M) (x : M)
    (hpi : Nontrivial (HomotopyGroup.Pi 2 M x)) :
    ∃ C : ℝ, 0 < C ∧ ∀ alpha : ℝ, 1 ≤ alpha → alpha ≤ 2 →
      ∃ f : ℕ → aZ → M,
        (∀ j, Qh (𝓡 2) (𝓡 n) ∞ (f j)) ∧
        (∀ j, ¬ aFp (f j)) ∧
        (∀ j, aMi g alpha (f j) < C) ∧
        Tendsto (fun j => aMi g alpha (f j)) atTop
          (𝓝 (sInf (bZV g alpha))) := by
  obtain ⟨f0, hf0, hn0⟩ := nS7 (n := n) x hpi
  obtain ⟨C, hC, hbound⟩ := sRM g f0 hf0
  refine ⟨C, hC, fun alpha aal htwo => ?_⟩
  obtain ⟨f, hf, hn, _, hlim⟩ := sJj g alpha x hpi
  have hinf : sInf (bZV g alpha) ≤ aMi g alpha f0 :=
    csInf_le (jhi g alpha) ⟨f0, hf0, hn0, rfl⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hlim (gt_mem_nhds (hinf.trans_lt (hbound alpha aal htwo))))
  exact ⟨fun j => f (j + N), fun j => hf _, fun j => hn _,
    fun j => hN _ (Nat.le_add_left _ _), hlim.comp (tendsto_add_atTop_nat N)⟩
end aun
namespace q6
theorem sRN
    {n : ℕ} {M : Type u} [UniformSpace M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    [CompactSpace M] [T2Space M]
    {X : Type*} [Qb X]
    (f : ℕ → C(X, M)) (f0 : C(X, M))
    (hlim : TendstoUniformly (fun j => (f j : X → M)) f0 atTop) :
    ∀ᶠ j in atTop, (f j).Homotopic f0 := by
  obtain ⟨C, U, hU, hdiag, h0, h1, _, hs⟩ :=
    Proofs.lT.eHW (M := M) (𝓡 n) isCompact_univ 0
  have hUn : U ∈ 𝓤 M := by
    rw [← nhdsSet_diagonal_eq_uniformity]
    exact hU.mem_nhdsSet.mpr hdiag
  filter_upwards [hlim U hUn] with j hj
  refine ⟨{
    toFun := fun p => C ((p.1 : ℝ), f0 p.2, f j p.2)
    continuous_toFun := ?_
    map_zero_left := fun x => h0 _ _
    map_one_left := fun x => h1 _ (hj x)
  }⟩
  apply continuous_iff_continuousAt.mpr
  intro p
  exact (hs _ ⟨p.1.property, hj p.2⟩).continuousAt.comp
    ((continuous_subtype_val.comp continuous_fst).continuousAt.prodMk
      ((f0.continuous.comp continuous_snd).continuousAt.prodMk
        ((f j).continuous.comp continuous_snd).continuousAt))
end q6
theorem sRO
    {n : ℕ} {M : Type u} [UniformSpace M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    [CompactSpace M] [T2Space M]
    (f : ℕ → C(aZ, M)) (f0 : C(aZ, M))
    (hn : ∀ j, ¬ aFp (f j))
    (hlim : TendstoUniformly (fun j => (f j : aZ → M)) f0 atTop) :
    ¬ aFp f0 := by
  obtain ⟨j, hj⟩ := (q6.sRN (n := n) f f0 hlim).exists
  rintro ⟨_, x, hx⟩
  exact hn j ⟨(f j).continuous, x, hj.trans hx⟩
theorem nUs
    [CompactSpace M] [T2Space M]
    (g : RiemannianMetric n M) {alpha C : ℝ} (ha : 1 < alpha)
    (f : ℕ → aZ → M) (hf : ∀ j, Qh (𝓡 2) (𝓡 n) ∞ (f j))
    (hn : ∀ j, ¬ aFp (f j))
    (hbound : ∀ j, aMi g alpha (f j) ≤ C) :
    ∃ (f0 : C(aZ, M)) (k : ℕ → ℕ), StrictMono k ∧
      ¬ aFp f0 ∧
      Tendsto (fun j => (⟨f (k j), (hf (k j)).continuous⟩ : C(aZ, M)))
        atTop (𝓝 f0) := by
  obtain ⟨d, e, he, hei, _⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 n) (M := M)
  let : MetricSpace M := hei.isEmbedding.comapMetricSpace e
  have hi : Isometry e := fun _ _ => rfl
  have bVS : Equicontinuous f := hi.isUniformInducing.equicontinuous_iff.mpr
    (q6.sRP g e he ha f hf hbound)
  let F : ℕ → aZ →ᵇ M := fun j =>
    BoundedContinuousFunction.mkOfCompact ⟨f j, (hf j).continuous⟩
  have fEd : Equicontinuous ((↑) : range F → aZ → M) := by
    have heq : (fun v : range F => (fun p => F v.2.choose p)) =
        ((↑) : range F → aZ → M) := by
      funext v p
      exact congrArg (fun w : aZ →ᵇ M => w p) v.2.choose_spec
    rw [← heq]
    exact bVS.comp fun v : range F => v.2.choose
  have hc : Qr (closure (range F)) :=
    BoundedContinuousFunction.arzela_ascoli univ isCompact_univ (range F)
      (fun _ _ _ => mem_univ _) fEd
  obtain ⟨v, _, k, hk, hlim⟩ := hc.tendsto_subseq
    (fun j => subset_closure (mem_range_self j))
  have hv := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hlim
  refine ⟨v.toContinuousMap, k, hk, ?_, ?_⟩
  · exact sRO (n := n)
      (fun j => ⟨f (k j), (hf (k j)).continuous⟩) v.toContinuousMap (fun j => hn (k j)) hv
  · exact ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
      (fun _ _ => hv.tendstoUniformlyOn)
namespace q6
section sRQ
variable {X E F : Type*} [Qp X] [Qi E]
  [Qi F] {mu : Measure X} {q : ℝ≥0∞}
private theorem kMJ {u : X → E} {v : X → F}
    (hu : MemLp u q mu) (hv : MemLp v q mu) : MemLp (fun z => (u z, v z)) q mu :=
  (hu.norm.add hv.norm).of_le (hu.1.prodMk hv.1) (Eventually.of_forall fun z => by
    simp only [Prod.norm_def, Pi.add_apply, Real.norm_of_nonneg (add_nonneg
      (norm_nonneg _) (norm_nonneg _))]
    exact max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _))
private theorem kMK {u : ℕ → X → E} {v : ℕ → X → F}
    {u0 : X → E} {v0 : X → F} (hq : 1 ≤ q)
    (hu : ∀ j, AEStronglyMeasurable (u j) mu) (hv : ∀ j, AEStronglyMeasurable (v j) mu)
    (hu0 : AEStronglyMeasurable u0 mu) (hv0 : AEStronglyMeasurable v0 mu)
    (hlu : Tendsto (fun j => eLpNorm (u j - u0) q mu) atTop (𝓝 0))
    (hlv : Tendsto (fun j => eLpNorm (v j - v0) q mu) atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm (fun z => (u j z, v j z) - (u0 z, v0 z)) q mu)
      atTop (𝓝 0) := by
  have hb (j : ℕ) : eLpNorm (fun z => (u j z, v j z) - (u0 z, v0 z)) q mu ≤
      eLpNorm (u j - u0) q mu + eLpNorm (v j - v0) q mu := by
    calc
      _ ≤ eLpNorm (fun z => ‖u j z - u0 z‖ + ‖v j z - v0 z‖) q mu :=
        eLpNorm_mono (fun z => by
          rw [Real.norm_of_nonneg (by positivity), Prod.norm_def]
          exact max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _))
      _ ≤ _ := by
        have hh := eLpNorm_add_le ((hu j).sub hu0).norm ((hv j).sub hv0).norm hq
        rw [eLpNorm_norm, eLpNorm_norm] at hh
        convert! hh using 1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using hlu.add hlv) (fun _ => bot_le) hb
private theorem nVI [IsFiniteMeasure mu]
    {u : ℕ → X → E} {u0 : X → E}
    (hu : ∀ j, AEStronglyMeasurable (u j) mu) (hu0 : AEStronglyMeasurable u0 mu)
    (hlim : TendstoUniformly u u0 atTop) :
    Tendsto (fun j => eLpNorm (u j - u0) q mu) atTop (𝓝 0) := by
  have htop : Tendsto (fun j => eLpNorm (u j - u0) ∞ mu) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_atTop_zero]
    intro eps oQ
    by_cases ht : eps = ⊤
    · exact ⟨0, fun _ _ => by rw [ht]; exact le_top⟩
    have faF : 0 < eps.toReal := ENNReal.toReal_pos oQ.ne' ht
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformly_iff.mp hlim eps.toReal faF)
    refine ⟨N, fun j hj => ?_⟩
    rw [eLpNorm_exponent_top]
    have hh := eLpNormEssSup_le_of_ae_bound (μ := mu)
      (Eventually.of_forall fun z => show ‖(u j - u0) z‖ ≤ eps.toReal from by
        rw [Pi.sub_apply, ← dist_eq_norm, dist_comm]
        exact (hN j hj z).le)
    simpa only [ENNReal.ofReal_toReal ht] using hh
  have hconst : mu univ ^ (1 / q.toReal) ≠ ⊤ := by finiteness
  have hm := (ENNReal.continuousAt_mul_const (b := 0) (Or.inl hconst)).tendsto.comp htop
  have hm' : Tendsto (fun j => eLpNorm (u j - u0) ∞ mu * mu univ ^ (1 / q.toReal))
      atTop (𝓝 0) := by simpa only [Function.comp_def, zero_mul] using hm
  have hb (j : ℕ) : eLpNorm (u j - u0) q mu ≤
      eLpNorm (u j - u0) ∞ mu * mu univ ^ (1 / q.toReal) := by
    simpa only [ENNReal.toReal_top, div_zero, sub_zero] using
      eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := q) (q := ∞) le_top ((hu j).sub hu0)
  have hz : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0) := tendsto_const_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hz hm' (fun _ => bot_le) hb
end sRQ
alias aeYs := kMJ
alias nVJ := kMK
alias sRR := nVI
private theorem g9C {E : Type*} [Qi E]
    {v : aW → E} (hv : Qj v) (c : aW) (r : ℝ) (q : ℝ≥0∞) :
    MemLp v q (volume.restrict (Metric.ball c r)) := by
  let : IsFiniteMeasure (volume.restrict (Metric.ball c r)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  obtain ⟨C, hC⟩ := (isCompact_closedBall c r).bddAbove_image hv.norm.continuousOn
  apply MemLp.of_bound hv.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
  exact hC ⟨z, Metric.ball_subset_closedBall hz, rfl⟩
alias jio := g9C
private theorem sRS
    {E : Type*} [Qi E] [Qn ℝ E]
    (u : ℕ → aW → E) (u0 phi : aW → E) (hu0 : Qj u0)
    (jw : Qj phi) (hlim : TendstoUniformly u u0 atTop)
    {S : Set aW} (hS : Qr S) (hSne : S.Nonempty) {c : E} {r : ℝ}
    (hval : ∀ z ∈ S, u0 z ∈ Metric.ball c r) :
    ∃ delta : ℝ, 0 < delta ∧
      (∀ t : ℝ, |t| < delta → ∀ z ∈ S, u0 z + t • phi z ∈ Metric.closedBall c r) ∧
      ∀ᶠ j in atTop, ∀ t : ℝ, |t| < delta →
        ∀ z ∈ S, u j z + t • phi z ∈ Metric.closedBall c r := by
  obtain ⟨z0, hz0, hmax⟩ := hS.exists_isMaxOn hSne
    (hu0.dist continuous_const).continuousOn
  let m := dist (u0 z0) c
  have hmr : m < r := hval z0 hz0
  obtain ⟨P0, hP0⟩ := hS.bddAbove_image jw.norm.continuousOn
  let P := max P0 0
  have hP : 0 ≤ P := le_max_right _ _
  have kML (z) (hz : z ∈ S) : ‖phi z‖ ≤ P :=
    (hP0 ⟨z, hz, rfl⟩).trans (le_max_left _ _)
  let eta := (r - m) / 2
  let delta := eta / (P + 1)
  have jh : 0 < eta := by dsimp [eta]; linarith
  have hdelta : 0 < delta := div_pos jh (by linarith)
  have cYs (t : ℝ) (ht : |t| < delta) (z) (hz : z ∈ S) : ‖t • phi z‖ ≤ eta := by
    rw [norm_smul, Real.norm_eq_abs]
    have cQ : |t| * (P + 1) < eta := (lt_div_iff₀ (by linarith)).mp ht
    have hb := mul_le_mul_of_nonneg_left (kML z hz) (abs_nonneg t)
    nlinarith
  refine ⟨delta, hdelta, ?_, ?_⟩
  · intro t ht z hz
    apply Metric.mem_closedBall.mpr
    have hdist : dist (u0 z + t • phi z) c ≤ dist (u0 z) c + ‖t • phi z‖ := by
      simpa only [dist_eq_norm, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using
        norm_add_le (u0 z - c) (t • phi z)
    have hm : dist (u0 z) c ≤ m := hmax hz
    have hb := cYs t ht z hz
    dsimp [eta] at hb
    linarith
  · filter_upwards [Metric.tendstoUniformly_iff.mp hlim eta jh] with j hj t ht z hz
    apply Metric.mem_closedBall.mpr
    have hdist : dist (u j z + t • phi z) c ≤
        dist (u j z) (u0 z) + dist (u0 z) c + ‖t • phi z‖ := by
      have ha : dist (u j z + t • phi z) c ≤ dist (u j z) c + ‖t • phi z‖ := by
        simpa only [dist_eq_norm, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using
          norm_add_le (u j z - c) (t • phi z)
      linarith [dist_triangle (u j z) (u0 z) c]
    have hjz : dist (u j z) (u0 z) < eta := by simpa only [dist_comm] using hj z
    have hm : dist (u0 z) c ≤ m := hmax hz
    have hb := cYs t ht z hz
    dsimp [eta] at hjz hb
    linarith
set_option maxHeartbeats 1600000 in
theorem sRT [CompactSpace M] [T2Space M]
    (g : RiemannianMetric n M) {alpha C : ℝ} (ha : 1 ≤ alpha)
    (f : ℕ → aZ → M) (hf : ∀ j, ContMDiff (𝓡 2) (𝓡 n) ∞ (f j))
    (hn : ∀ j, ¬ aFp (f j))
    (hbound : ∀ j, aMi g alpha (f j) ≤ C)
    (zQ : Tendsto (fun j => aMi g alpha (f j)) atTop
      (𝓝 (sInf (bZV g alpha))))
    (f0 : C(aZ, M))
    (hlim : Tendsto (fun j => (⟨f j, (hf j).continuous⟩ : C(aZ, M)))
      atTop (𝓝 f0)) (p : aZ) :
    let c := chartAt (EuclideanSpace ℝ (Fin n)) (f0 p)
    let cs := chartAt aW p
    ∃ (e : M → EuclideanSpace ℝ (Fin n)) (r r0 : ℝ)
      (V : Fin 2 → aW → EuclideanSpace ℝ (Fin n)),
      ContMDiff (𝓡 n) (𝓡 n) ∞ e ∧ 0 < r ∧ 0 < r0 ∧
      Metric.closedBall (c (f0 p)) r0 ⊆ c.target ∧
      (∀ z ∈ Metric.closedBall (cs p) r,
        f0 (cs.symm z) ∈ c.source ∧ e (f0 (cs.symm z)) = c (f0 (cs.symm z))) ∧
      (∀ i, MemLp (V i) (ENNReal.ofReal (2 * alpha))
        (volume.restrict (Metric.ball (cs p) r))) ∧
      (∀ i (phi : aW → ℝ), ContDiff ℝ ∞ phi → HasCompactSupport phi →
        tsupport phi ⊆ Metric.ball (cs p) r →
        (∫ z in Metric.ball (cs p) r, phi z • V i z) =
          -(∫ z in Metric.ball (cs p) r,
            fderiv ℝ phi z (EuclideanSpace.basisFun (Fin 2) ℝ i) • c (f0 (cs.symm z)))) ∧
      ∀ phi : aW → EuclideanSpace ℝ (Fin n), ContDiff ℝ ∞ phi →
        HasCompactSupport phi → tsupport phi ⊆ Metric.ball (cs p) r →
        let state := fun z => (e (f0 (cs.symm z)), (V 0 z, V 1 z))
        let test := fun z => (phi z, aWe phi z)
        ∃ delta : ℝ, 0 < delta ∧ ∀ t : ℝ, |t| < delta →
          (∀ z ∈ Metric.closedBall (cs p) r,
            e (f0 (cs.symm z)) + t • phi z ∈ Metric.closedBall (c (f0 p)) r0) ∧
          IntegrableOn (fun z => bOl g (f0 p) alpha z (state z + t • test z))
            (Metric.ball (cs p) r) ∧
          (∫ z in Metric.ball (cs p) r, bOl g (f0 p) alpha z (state z)) ≤
            ∫ z in Metric.ball (cs p) r,
              bOl g (f0 p) alpha z (state z + t • test z) := by
  let : UniformSpace M := uniformSpaceOfCompactR1
  let c := chartAt (EuclideanSpace ℝ (Fin n)) (f0 p)
  let cs := chartAt aW p
  obtain ⟨e, r, r0, k, he, hr, hr0, hk, hKt, hlocal, htail, V, hVp, af3, awx⟩ :=
    nVK g ha f hf hn hbound zQ f0 hlim p
  let O := Metric.ball (cs p) r
  let S := Metric.closedBall (cs p) r
  let K := Metric.closedBall (c (f0 p)) r0
  let mu := volume.restrict O
  let q := ENNReal.ofReal (2 * alpha)
  let : IsFiniteMeasure mu := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let u := fun j => e ∘ f (k j) ∘ cs.symm
  let u0 := e ∘ f0 ∘ cs.symm
  let state := fun z => (u0 z, (V 0 z, V 1 z))
  let W := fun j z => (u j z, aWe (u j) z)
  have hq : 1 ≤ q := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hu (j : ℕ) : ContDiff ℝ ∞ (u j) :=
    contMDiff_iff_contDiff.mp (he.comp ((hf _).comp (aTh p)))
  have hu0 : Continuous u0 := he.continuous.comp (f0.continuous.comp
    (aTh p).continuous)
  have hpair (j : ℕ) : Continuous (aWe (u j)) :=
    (((hu j).continuous_fderiv (by simp)).clm_apply continuous_const).prodMk
      (((hu j).continuous_fderiv (by simp)).clm_apply continuous_const)
  have hW (j : ℕ) : MemLp (W j) q mu :=
    g9C ((hu j).continuous.prodMk (hpair j)) (cs p) r q
  have bB3 : MemLp state q mu := kMJ
    (g9C hu0 (cs p) r q) (kMJ (hVp 0) (hVp 1))
  have hfU : TendstoUniformly f f0 atTop := tendstoUniformlyOn_univ.mp
    (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hlim univ isCompact_univ)
  have huU : TendstoUniformly u u0 atTop :=
    ((CompactSpace.uniformContinuous_of_continuous he.continuous).comp_tendstoUniformly
      (fun U hU => hk.tendsto_atTop.eventually (hfU U hU))).comp cs.symm
  have bVV : Tendsto (fun j => eLpNorm (u j - u0) q mu) atTop (𝓝 0) :=
    nVI (fun j => (hu j).continuous.aestronglyMeasurable)
      hu0.aestronglyMeasurable huU
  have a6q : Tendsto (fun j => eLpNorm (fun z =>
      aWe (u j) z - (V 0 z, V 1 z)) q mu) atTop (𝓝 0) :=
    kMK hq (fun j => ((hpair j).fst).aestronglyMeasurable)
      (fun j => ((hpair j).snd).aestronglyMeasurable) (hVp 0).1 (hVp 1).1
        ((awx 0).comp hk.tendsto_atTop) ((awx 1).comp hk.tendsto_atTop)
  have dkp : Tendsto (fun j => eLpNorm (W j - state) q mu) atTop (𝓝 0) :=
    kMK hq (fun j => (hu j).continuous.aestronglyMeasurable)
      (fun j => (hpair j).aestronglyMeasurable) hu0.aestronglyMeasurable
        ((hVp 0).1.prodMk (hVp 1).1) bVV a6q
  refine ⟨e, r, r0, fun i z => V i z, he, hr, hr0, hKt, fun z hz =>
    ⟨(hlocal z hz).1, (hlocal z hz).2.1⟩, hVp, af3, ?_⟩
  intro phi jw hcompact hsub
  let test := fun z => (phi z, aWe phi z)
  have sRU : Continuous test := jw.continuous.prodMk
    (((jw.continuous_fderiv (by simp)).clm_apply continuous_const).prodMk
      ((jw.continuous_fderiv (by simp)).clm_apply continuous_const))
  have nVL : MemLp test q mu := g9C sRU (cs p) r q
  obtain ⟨delta, hdelta, cYo, hrange⟩ := sRS u u0 phi hu0
    jw.continuous huU (isCompact_closedBall _ _) (Metric.nonempty_closedBall.mpr hr.le)
      (fun z hz => (hlocal z hz).2.2)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hk.tendsto_atTop.eventually htail).and hrange)
  have sRV : K ⊆ (extChartAt (𝓡 n) (f0 p)).target := by
    intro y hy
    rw [extChartAt_target]
    exact ⟨hKt hy, ⟨y, rfl⟩⟩
  let Ws := fun j => W (j + N)
  have hshift := dkp.comp (tendsto_add_atTop_nat N)
  have jip (t : ℝ) (ht : |t| < delta) :
      (∀ j, Integrable (fun z => bOl g (f0 p) alpha z
        (Ws j z + t • test z)) mu) ∧
      Integrable (fun z => bOl g (f0 p) alpha z
        (state z + t • test z)) mu ∧
      Tendsto (fun j => ∫ z, bOl g (f0 p) alpha z
        (Ws j z + t • test z) ∂mu) atTop
          (𝓝 (∫ z, bOl g (f0 p) alpha z (state z + t • test z) ∂mu)) ∧
      Tendsto (fun j => eLpNorm (fun z =>
        bOl g (f0 p) alpha z (Ws j z + t • test z) -
          bOl g (f0 p) alpha z (state z + t • test z)) 1 mu)
        atTop (𝓝 0) := by
    apply nVM g ha p (f0 p) (isCompact_closedBall _ _) sRV
      (fun j z => Ws j z + t • test z) (fun z => state z + t • test z)
    · exact fun j => (hW _).add (nVL.const_smul t)
    · exact bB3.add (nVL.const_smul t)
    · simpa only [Pi.sub_def, Ws, Function.comp_def, add_sub_add_right_eq_sub] using hshift
    · intro j
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
      exact (hN (j + N) (Nat.le_add_left _ _)).2 t ht z (Metric.ball_subset_closedBall hz)
    · filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
      exact cYo t ht z (Metric.ball_subset_closedBall hz)
  have hbase := jip 0 (by simpa using hdelta)
  simp only [zero_smul, add_zero] at hbase
  refine ⟨delta, hdelta, fun t ht => ⟨cYo t ht, (jip t ht).2.1, ?_⟩⟩
  have acM (j : ℕ) : sInf (bZV g alpha) -
      aMi g alpha (f (k (j + N))) ≤
        (∫ z, bOl g (f0 p) alpha z (Ws j z + t • test z) ∂mu) -
          ∫ z, bOl g (f0 p) alpha z (Ws j z) ∂mu := by
    have aae : ∀ x ∈ cs.source ∩ cs ⁻¹' O,
        f (k (j + N)) x ∈ c.source ∧ e (f (k (j + N)) x) = c (f (k (j + N)) x) ∧
          e (f (k (j + N)) x) ∈ K := by
      intro x hx
      have hh := (hN (j + N) (Nat.le_add_left _ _)).1
        (cs x) (Metric.ball_subset_closedBall hx.2)
      rw [cs.left_inv hx.1] at hh
      exact ⟨hh.1, hh.2.1.self_of_nhds, Metric.ball_subset_closedBall hh.2.2⟩
    have aRK : ∀ z ∈ O, e (f (k (j + N)) (cs.symm z)) + t • phi z ∈ K :=
      fun z hz => (hN (j + N) (Nat.le_add_left _ _)).2 t ht z
        (Metric.ball_subset_closedBall hz)
    have hh := sRW g (by linarith : 0 ≤ alpha) p (f0 p) t
      (f (k (j + N))) (hf _) (hn _) e he phi jw hcompact hsub (convex_closedBall _ _)
        hKt aae aRK
    have hd (z : aW) : aWe (fun y => u (j + N) y + t • phi y) z =
        aWe (u (j + N)) z + t • aWe phi z := by
      have hh := ((hu (j + N)).differentiable (by simp) z).hasFDerivAt.add
        (((jw.differentiable (by simp)) z).hasFDerivAt.const_smul t)
      have hh' : fderiv ℝ (fun y => u (j + N) y + t • phi y) z =
          fderiv ℝ (u (j + N)) z + t • fderiv ℝ phi z := hh.fderiv
      unfold aWe
      rw [hh']
      rfl
    change _ ≤ ∫ z in O,
      bOl g (f0 p) alpha z
        (u (j + N) z + t • phi z,
          aWe (fun y => u (j + N) y + t • phi y) z) -
        bOl g (f0 p) alpha z (W (j + N) z) at hh
    simp_rw [hd] at hh
    change _ ≤ ∫ z, bOl g (f0 p) alpha z (Ws j z + t • test z) -
      bOl g (f0 p) alpha z (Ws j z) ∂mu at hh
    rwa [integral_sub ((jip t ht).1 j) (hbase.1 j)] at hh
  have hE := zQ.comp (hk.tendsto_atTop.comp (tendsto_add_atTop_nat N))
  have hleft : Tendsto (fun j => sInf (bZV g alpha) -
      aMi g alpha (f (k (j + N)))) atTop
        (𝓝 (sInf (bZV g alpha) -
          sInf (bZV g alpha))) := tendsto_const_nhds.sub hE
  have hright := (jip t ht).2.2.1.sub hbase.2.2.1
  have hineq := le_of_tendsto_of_tendsto' hleft hright acM
  change (∫ z, bOl g (f0 p) alpha z (state z) ∂mu) ≤
    ∫ z, bOl g (f0 p) alpha z (state z + t • test z) ∂mu
  exact sub_nonneg.mp (by simpa only [sub_self] using hineq)
set_option maxHeartbeats 1600000 in
theorem sRX [CompactSpace M] [T2Space M]
    (g : RiemannianMetric n M) {alpha C : ℝ} (ha : 1 ≤ alpha)
    (f : ℕ → aZ → M) (hf : ∀ j, Qh (𝓡 2) (𝓡 n) ∞ (f j))
    (hn : ∀ j, ¬ aFp (f j))
    (hbound : ∀ j, aMi g alpha (f j) ≤ C)
    (zQ : Tendsto (fun j => aMi g alpha (f j)) atTop
      (𝓝 (sInf (bZV g alpha))))
    (f0 : C(aZ, M))
    (hlim : Tendsto (fun j => (⟨f j, (hf j).continuous⟩ : C(aZ, M)))
      atTop (𝓝 f0)) (p : aZ) : Nonempty (g9D g alpha f0 p) := by
  obtain ⟨e, r, r0, V, he, hr, hr0, hKt, hlocal, hV, aaj, ai4⟩ :=
    sRT g ha f hf hn hbound zQ f0 hlim p
  let cs := chartAt aW p
  let c := chartAt (Qa ℝ (Fin n)) (f0 p)
  let O := Metric.ball (cs p) r
  let S := Metric.closedBall (cs p) r
  let mu := volume.restrict O
  let u := e ∘ f0 ∘ cs.symm
  let q := ENNReal.ofReal (2 * alpha)
  let : IsFiniteMeasure mu := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hq : 1 ≤ q := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hu : Qj u := he.continuous.comp
    (f0.continuous.comp (aTh p).continuous)
  have hueq : EqOn u (crd (n := n) f0 p) S :=
    fun z hz => (hlocal z hz).2
  have nVN : u =ᵐ[mu] crd (n := n) f0 p := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    exact hueq (Metric.ball_subset_closedBall hz)
  have hup : MemLp (crd (n := n) f0 p) q mu :=
    MemLp.ae_eq nVN (g9C hu (cs p) r q)
  have be4 (phi : aW → Qa ℝ (Fin n))
      (jw : ContDiff ℝ ∞ phi) (hcompact : Qt phi)
      (hsub : tsupport phi ⊆ O) :
      IntegrableOn (a6l g (f0 p) alpha
        (crd (n := n) f0 p) V phi) O ∧
      (∫ z in O, a6l g (f0 p) alpha
        (crd (n := n) f0 p) V phi z) = 0 := by
    obtain ⟨delta, hdelta, hmin⟩ := ai4 phi jw hcompact hsub
    have hzero : |(0 : ℝ)| < delta := by simpa using hdelta
    have hbase : IntegrableOn (fun z => bOl g (f0 p) alpha z
        (u z, (V 0 z, V 1 z))) O := by
      simpa only [zero_smul, add_zero, u, O, cs, Function.comp_apply] using! (hmin 0 hzero).2.1
    have hK : Metric.closedBall (c (f0 p)) r0 ⊆ (extChartAt (𝓡 n) (f0 p)).target := by
      simpa using hKt
    have hder := sRY g (f0 p) ha u phi hu jw V (cs p) r
      hV (isCompact_closedBall _ _) hK hdelta (fun t ht => (hmin t ht).1) hbase
    let energy := fun t : ℝ => ∫ z in O, bOl g (f0 p) alpha z
      ((u z, (V 0 z, V 1 z)) + t • (phi z, aWe phi z))
    have g9E : IsLocalMin energy 0 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hdelta] with t ht
      have ht' : |t| < delta := by
        simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using ht
      simpa only [energy, zero_smul, add_zero, u, O, cs, Function.comp_apply] using!
        (hmin t ht').2.2
    have a8G : (∫ z in O, a6l g (f0 p) alpha u V phi z) = 0 :=
      g9E.hasDerivAt_eq_zero hder.2
    have heq : a6l g (f0 p) alpha u V phi =ᵐ[mu]
        a6l g (f0 p) alpha (crd (n := n) f0 p) V phi := by
      filter_upwards [nVN] with z hz
      simp only [a6l, hz]
    exact ⟨hder.1.congr heq, (integral_congr_ae heq).symm.trans a8G⟩
  refine ⟨{
    radius := r
    radius_pos := hr
    nVO := fun z hz => (hlocal z hz).1
    a8N := hu.continuousOn.congr (fun z hz => (hueq hz).symm)
    bHT := hup
    column := V
    bgN := hV
    aUg := ?_
    gnk := fun phi jw hc hs => (be4 phi jw hc hs).1
    variation_zero := fun phi jw hc hs => (be4 phi jw hc hs).2
  }⟩
  intro i a phi jw hcompact hsub
  let L : Qa ℝ (Fin n) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin n => ℝ) a
  have hleft : Integrable (fun z => phi z • V i z) mu :=
    (MemLp.integrable hq (hV i)).locallyIntegrable.integrable_smul_left_of_hasCompactSupport
      jw.continuous hcompact
  have hright : Integrable (fun z =>
      fderiv ℝ phi z (EuclideanSpace.basisFun (Fin 2) ℝ i) •
        crd (n := n) f0 p z) mu :=
    (MemLp.integrable hq hup).locallyIntegrable.integrable_smul_left_of_hasCompactSupport
      ((jw.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hcompact.fderiv_apply ℝ _)
  have hh := congrArg L (aaj i phi jw hcompact hsub)
  change L (∫ z, phi z • V i z ∂mu) = L (-(∫ z,
    fderiv ℝ phi z (EuclideanSpace.basisFun (Fin 2) ℝ i) •
      crd (n := n) f0 p z ∂mu)) at hh
  rw [map_neg, ← L.integral_comp_comm hleft, ← L.integral_comp_comm hright] at hh
  have hh' := congrArg Neg.neg hh
  simp only [neg_neg] at hh'
  simpa only [L, PiLp.proj_apply, map_smul, smul_eq_mul, EuclideanSpace.basisFun_apply,
    crd, Function.comp_apply, mul_comm] using hh'.symm
end q6
theorem sRZ
    [CompactSpace M] [T2Space M] [SecondCountableTopology M]
    (g : RiemannianMetric n M) (x : M) (hpi : Nontrivial (HomotopyGroup.Pi 2 M x))
    {a6m alpha : ℝ} (ha : alpha ∈ Ioo 1 (1 + a6m)) (h2 : alpha ≤ 2) :
    ∃ u : q6.gmQ g a6m alpha, ¬ aFp u.map ∧
      ∃ (C : ℝ) (f : ℕ → aZ → M)
        (hf : ∀ j, Qh (𝓡 2) (𝓡 n) ∞ (f j)),
        (∀ j, ¬ aFp (f j)) ∧
        (∀ j, aMi g alpha (f j) ≤ C) ∧
        Tendsto (fun j => aMi g alpha (f j)) atTop
          (𝓝 (sInf (bZV g alpha))) ∧
        Tendsto (fun j => (⟨f j, (hf j).continuous⟩ : C(aZ, M))) atTop (𝓝 u.map) := by
  obtain ⟨C, _, hseq⟩ := sRL g x hpi
  obtain ⟨f, hf, hn, hbound, zQ⟩ := hseq alpha ha.1.le h2
  obtain ⟨f0, k, hk, hn0, hlim⟩ := nUs g ha.1
    f hf hn (fun j => (hbound j).le)
  let F := fun j => f (k j)
  have hF (j) : Qh (𝓡 2) (𝓡 n) ∞ (F j) := hf _
  have hFn (j) : ¬ aFp (F j) := hn _
  have hFb (j) : aMi g alpha (F j) ≤ C := (hbound _).le
  have hFe := zQ.comp hk.tendsto_atTop
  have lC (p) : Nonempty (q6.g9D g alpha f0 p) :=
    q6.sRX g ha.1.le F hF hFn hFb hFe f0 hlim p
  let u : q6.gmQ g a6m alpha :=
    ⟨ha, f0, fun p => Classical.choice (lC p)⟩
  exact ⟨u, hn0, C, F, hF, hFn, hFb, hFe, hlim⟩
end PoincareMT
end
end
section
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
noncomputable def g9B (g : RiemannianMetric n M)
    (f : aZ → M) (z : ℂ) : ℂ :=
  let G := xZ g (f ∘ aeJ) (Complex.orthonormalBasisOneI.repr z)
  ((G 0 0 - G 1 1 : ℝ) : ℂ) + Complex.I * ((-2 * G 0 1 : ℝ) : ℂ)
theorem sRI (g : RiemannianMetric n M)
    (f : aZ → M) (hf : Qh (𝓡 2) (𝓡 n) ∞ f)
    (ai3 : ceB g f) :
    Differentiable ℂ (g9B g f) := by
  intro z
  have hG (i j : Fin 2) := cOQ g
    (hf.comp bds) i j
  have hcr := sRH g f hf ai3
    (Complex.orthonormalBasisOneI.repr z)
  apply q6.sQa
    (((hG 0 0).sub (hG 1 1)).differentiable (by simp) _)
    ((contDiff_const.mul (hG 0 1)).differentiable (by simp) _)
    hcr.1 hcr.2
theorem sRJ (g : RiemannianMetric n M)
    (f : aZ → M) (z : ℂ) :
    ‖g9B g f z‖ ≤
      4 * bBX g f (Complex.orthonormalBasisOneI.repr z) := by
  let p := Complex.orthonormalBasisOneI.repr z
  let G := xZ g (f ∘ aeJ) p
  have h0 : 0 ≤ G 0 0 := bZU g _ p 0
  have h1 : 0 ≤ G 1 1 := bZU g _ p 1
  have hdet := dj4 g (f ∘ aeJ) p
  rw [Matrix.det_fin_two, d3x g (f ∘ aeJ) p 1 0] at hdet
  change 0 ≤ G 0 0 * G 1 1 - G 0 1 * G 0 1 at hdet
  have hreal : |G 0 0 - G 1 1| ≤ G 0 0 + G 1 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have nVH : |-2 * G 0 1| ≤ G 0 0 + G 1 1 :=
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (G 0 0 - G 1 1)]) (by positivity)
  calc
    ‖g9B g f z‖ ≤
        ‖((G 0 0 - G 1 1 : ℝ) : ℂ)‖ + ‖Complex.I * ((-2 * G 0 1 : ℝ) : ℂ)‖ := norm_add_le _ _
    _ = |G 0 0 - G 1 1| + |-2 * G 0 1| := by
      rw [norm_mul, Complex.norm_I, one_mul]
      simp only [Complex.norm_real, Real.norm_eq_abs]
    _ ≤ 2 * (G 0 0 + G 1 1) := by linarith
    _ = 4 * bBX g f p := by
      unfold bBX agl
      rw [Matrix.trace_fin_two]
      dsimp only [G]
      ring
theorem sRK (g : RiemannianMetric n M)
    (f : aZ → M) (hf : Qh (𝓡 2) (𝓡 n) ∞ f)
    (ai3 : ceB g f) (z : ℂ) : g9B g f z = 0 := by
  obtain ⟨C, hC, hbound⟩ := nS6 g f (hf.of_le (by simp))
  apply q6.sP9
    (sRI g f hf ai3) (C := 64 * C) (by positivity) _ z
  intro w
  have h := (sRJ g f w).trans
    (mul_le_mul_of_nonneg_left (hbound (Complex.orthonormalBasisOneI.repr w)) (by norm_num))
  calc
    _ ≤ 4 * (C * (16 / (‖Complex.orthonormalBasisOneI.repr w‖ ^ 2 + 4) ^ 2)) := h
    _ = (64 * C) / (‖w‖ ^ 2 + 4) ^ 2 := by
      rw [LinearIsometryEquiv.norm_map]
      ring
theorem sQw (g : RiemannianMetric n M)
    (f : aZ → M) (hf : Qh (𝓡 2) (𝓡 n) ∞ f)
    (ai3 : ceB g f) (p : aW) :
    xZ g (f ∘ aeJ) p 0 0 =
        xZ g (f ∘ aeJ) p 1 1 ∧
      xZ g (f ∘ aeJ) p 0 1 = 0 := by
  have h := sRK g f hf ai3
    (Complex.orthonormalBasisOneI.repr.symm p)
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp only [g9B, LinearIsometryEquiv.apply_symm_apply,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, mul_zero, one_mul, zero_add, sub_zero, add_zero,
    Complex.zero_re, Complex.zero_im] at hr hi
  exact ⟨sub_eq_zero.mp hr, by linarith⟩
end PoincareMT
end
section
open Set Filter VectorField Bundle
open ComplexConjugate
open scoped Manifold ContDiff Bundle Topology NNReal
noncomputable section
namespace PoincareMT.q6
private abbrev Plane := Qa ℝ (Fin 2)
theorem sNP
    {M : Type*} [Qb M] [T3Space M]
    [Qd Plane M] [Qe (𝓡 2) ∞ M]
    (g : RiemannianMetric 2 M)
    (rho : M → ℝ) (jD : Qh (𝓡 2) 𝓘(ℝ, ℝ) ∞ rho)
    (kZ : ∀ r : ℝ, Qr (rho ⁻¹' Icc (-r) r))
    (K : ℝ≥0) (hK : 0 < K)
    (hbound : ∀ x v, |mvfderiv (𝓡 2) rho x v| ≤ K * g.cV x v) :
    mC g := by
  let : Bundle.RiemannianBundle (Qf (𝓡 2) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle Plane (Qf (𝓡 2) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 2) M
  have zO : LipschitzWith K rho := by
    intro x y
    exact g.dxK (jD.of_le (by simp)) hK hbound x y
  change CompleteSpace M
  apply EMetric.complete_of_cauchySeq_tendsto
  intro u hu
  have hcu := zO.uniformContinuous.comp_cauchySeq hu
  obtain ⟨r, hr⟩ := hcu.isBounded_range.exists_norm_le
  have sN6 (i : ℕ) : u i ∈ rho ⁻¹' Icc (-r) r := by
    have hb : |rho (u i)| ≤ r := by
      simpa only [Real.norm_eq_abs, Function.comp_apply] using hr _ (mem_range_self i)
    exact abs_le.mp hb
  obtain ⟨x, -, phi, jw, hx⟩ := (kZ r).tendsto_subseq sN6
  exact ⟨x, tendsto_nhds_of_cauchySeq_of_subseq hu jw.tendsto_atTop hx⟩
theorem sN7 (F : Plane ≃ₘ[ℝ] Plane) :
    ∃ H : aZ ≃ₜ aZ,
      H aF6 = aF6 ∧
      (∀ z, H (aeJ z) = aeJ (F z)) ∧
      Qg (𝓡 2) (𝓡 2) ∞ H {aF6}ᶜ ∧
      Qg (𝓡 2) (𝓡 2) ∞ H.symm {aF6}ᶜ := by
  have hs : arU.symm.source = univ := by simp [arU]
  have hemb : Topology.IsEmbedding aeJ :=
    (arU.symm.isOpenEmbedding hs).isEmbedding
  have hr : range aeJ = {aF6}ᶜ := by
    simpa [hs, aeJ, arU] using
      arU.symm.image_source_eq_target
  let E := OnePoint.equivOfIsEmbeddingOfRangeEq aF6 aeJ hemb hr
  let H := E.symm.trans (F.toHomeomorph.onePointCongr.trans E)
  have hE (z : Plane) : E (z : OnePoint Plane) = aeJ z := rfl
  have hEp : E OnePoint.infty = aF6 := rfl
  have hH (z : Plane) : H (aeJ z) = aeJ (F z) := by
    rw [← hE z]
    simp only [H, Homeomorph.trans_apply, E.symm_apply_apply]
    rfl
  have hHi (z : Plane) : H.symm (aeJ z) = aeJ (F.symm z) := by
    apply H.injective
    rw [H.apply_symm_apply, hH, F.apply_symm_apply]
  have hreg (K : aZ ≃ₜ aZ) (f : Plane → Plane)
      (hf : Qh (𝓡 2) (𝓡 2) ∞ f)
      (hK : ∀ z, K (aeJ z) = aeJ (f z)) :
      Qg (𝓡 2) (𝓡 2) ∞ K {aF6}ᶜ := by
    intro p hp
    have hps : p ∈ arU.source := by simpa [arU] using hp
    have lC : Qo (𝓡 2) (𝓡 2) ∞ arU p := by
      have hh : Qg (𝓡 2) (𝓡 2) ∞ arU arU.source := by
        rw [cOB]
        exact contMDiffOn_chart
      exact hh.contMDiffAt (arU.open_source.mem_nhds hps)
    apply ContMDiffAt.contMDiffWithinAt
    have hh := (bds.comp hf).contMDiffAt.comp p lC
    apply hh.congr_of_eventuallyEq
    filter_upwards [arU.open_source.mem_nhds hps] with q hq
    change K q = aeJ (f (arU q))
    rw [← hK]
    exact congrArg K (arU.left_inv hq).symm
  refine ⟨H, ?_, hH, hreg H F F.contMDiff hH, hreg H.symm F.symm F.symm.contMDiff hHi⟩
  rw [← hEp]
  simp only [H, Homeomorph.trans_apply, E.symm_apply_apply]
  rfl
private theorem sN8 (L : ℂ →L[ℝ] ℂ) (h : IsConformalMap L) :
    L Complex.I = Complex.I * L 1 ∨ L Complex.I = -Complex.I * L 1 := by
  rcases h.is_complex_or_conj_linear with ⟨K, hK⟩ | ⟨K, hK⟩
  · left
    rw [← hK]
    simpa only [ContinuousLinearMap.coe_restrictScalars', smul_eq_mul, mul_one]
      using K.map_smul Complex.I (1 : ℂ)
  · right
    have h1 : K 1 = L 1 := by
      simpa using congrArg (fun T : ℂ →L[ℝ] ℂ => T 1) hK
    have hi : K Complex.I = -L Complex.I := by
      simpa using congrArg (fun T : ℂ →L[ℝ] ℂ => T Complex.I) hK
    have hm : K Complex.I = Complex.I * K 1 := by
      simpa only [smul_eq_mul, mul_one] using K.map_smul Complex.I (1 : ℂ)
    rw [h1, hi] at hm
    linear_combination -hm
private theorem sN9
    {f : ℂ → ℂ} {S : Set ℂ} (hS : IsOpen S) (hSc : IsPreconnected S)
    (hf : Qu ℝ ∞ f S) (hc : ∀ z ∈ S, IsConformalMap (fderiv ℝ f z)) :
    (∀ z ∈ S, Qs ℂ f z) ∨
      (∀ z ∈ S, Qs ℂ (conj ∘ f) z) := by
  let L := fderiv ℝ f
  let sigma : ℂ → ℝ := fun z => (L z Complex.I / L z 1).im
  have hn (z : ℂ) (hz : z ∈ S) : L z 1 ≠ 0 := by
    simpa only [map_zero] using (hc z hz).injective.ne (one_ne_zero : (1 : ℂ) ≠ 0)
  have hd (z : ℂ) (hz : z ∈ S) : Qs ℝ f z :=
    (hf.contDiffAt (hS.mem_nhds hz)).differentiableAt (by simp)
  have hLc : ContinuousOn L S := hf.continuousOn_fderiv_of_isOpen hS (by simp)
  have hsig : Qc sigma S := Complex.continuous_im.comp_continuousOn
    ((hLc.clm_apply continuousOn_const).div (hLc.clm_apply continuousOn_const) hn)
  have kH (z : ℂ) (hz : z ∈ S) :
      (sigma z = 1 ∧ L z Complex.I = Complex.I * L z 1) ∨
        (sigma z = -1 ∧ L z Complex.I = -Complex.I * L z 1) := by
    rcases sN8 (L z) (hc z hz) with hh | hh
    · exact Or.inl ⟨by dsimp [sigma]; rw [hh, mul_div_cancel_right₀ _ (hn z hz)]; rfl, hh⟩
    · exact Or.inr ⟨by dsimp [sigma]; rw [hh, mul_div_cancel_right₀ _ (hn z hz)]; rfl, hh⟩
  have hsne (z : ℂ) (hz : z ∈ S) : sigma z ≠ 0 := by
    rcases kH z hz with hh | hh <;> rw [hh.1] <;> norm_num
  rcases hSc.mapsTo_Ioi_or_Iio hsig hsne with hpos | hneg
  · left
    intro z hz
    have he : L z Complex.I = Complex.I * L z 1 := by
      rcases kH z hz with hh | hh
      · exact hh.2
      · have h := hpos hz; rw [mem_Ioi, hh.1] at h; norm_num at h
    exact differentiableAt_complex_iff_differentiableAt_real.mpr
      ⟨hd z hz, by simpa only [smul_eq_mul] using he⟩
  · right
    intro z hz
    have he : L z Complex.I = -Complex.I * L z 1 := by
      rcases kH z hz with hh | hh
      · have h := hneg hz; rw [mem_Iio, hh.1] at h; norm_num at h
      · exact hh.2
    have hder := Complex.conjCLE.hasFDerivAt.comp z (hd z hz).hasFDerivAt
    apply differentiableAt_complex_iff_differentiableAt_real.mpr
    refine ⟨hder.differentiableAt, ?_⟩
    change fderiv ℝ (Complex.conjCLE ∘ f) z Complex.I =
      Complex.I • fderiv ℝ (Complex.conjCLE ∘ f) z 1
    rw [hder.fderiv]
    change conj (L z Complex.I) = Complex.I * conj (L z 1)
    rw [he]
    simp
private theorem sOa (c : ℂ) {r : ℝ} (hr : 0 < r) :
    IsPreconnected (Metric.ball c r \ {c}) := by
  let e := OpenPartialHomeomorph.univBall c r
  have he : Function.Injective e := (e.isOpenEmbedding (by simp [e])).injective
  have himg : e '' ({0}ᶜ : Set ℂ) = Metric.ball c r \ {c} := by
    rw [compl_eq_univ_sdiff, image_sdiff he]
    have hu : e '' univ = Metric.ball c r := by
      simpa [e, OpenPartialHomeomorph.univBall_target c hr] using e.image_source_eq_target
    rw [hu, image_singleton]
    simp [e]
  rw [← himg]
  apply (isPathConnected_compl_singleton_of_one_lt_rank
    (by rw [← Module.finrank_eq_rank]; norm_num) (0 : ℂ)).isConnected.isPreconnected.image
  exact (OpenPartialHomeomorph.continuous_univBall c r).continuousOn
theorem nUC
    {f : ℂ → ℂ} {c : ℂ} (hc : ContinuousAt f c)
    (hf : ∀ᶠ z in 𝓝[≠] c, Qm ℝ ∞ f z ∧ IsConformalMap (fderiv ℝ f z)) :
    Qm ℝ ∞ f c := by
  obtain ⟨r, hr, hball⟩ := (nhdsWithin_hasBasis Metric.nhds_basis_ball _).mem_iff.mp hf
  have hS : IsOpen (Metric.ball c r \ {c}) := Metric.isOpen_ball.sdiff isClosed_singleton
  have hs : Qu ℝ ∞ f (Metric.ball c r \ {c}) :=
    fun z hz => (hball hz).1.contDiffWithinAt
  have abP := sN9 hS (sOa c hr)
    hs (fun z hz => (hball hz).2)
  have hmem : Metric.ball c r \ {c} ∈ 𝓝[≠] c :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds c hr)) self_mem_nhdsWithin
  rcases abP with h | h
  · exact (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      (Filter.Eventually.mono hmem h) hc).contDiffAt.restrict_scalars ℝ
  · have ha : Qm ℝ ∞ (conj ∘ f) c :=
      (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      (Filter.Eventually.mono hmem h)
      (Complex.continuous_conj.continuousAt.comp hc)).contDiffAt.restrict_scalars ℝ
    have h := Complex.conjCLE.contDiff.contDiffAt.comp c ha
    change ContDiffAt ℝ ∞ (fun x => conj (conj (f x))) c at h
    simpa only [Complex.conj_conj] using h
private theorem sOb {f : Plane → Plane} {a : Plane}
    (hc : ContinuousAt f a)
    (hf : ∀ᶠ z in 𝓝[≠] a, Qm ℝ ∞ f z ∧ IsConformalMap (fderiv ℝ f z)) :
    Qm ℝ ∞ f a := by
  let C := Complex.orthonormalBasisOneI.repr
  let F : ℂ → ℂ := fun z => C.symm (f (C z))
  have he : C (C.symm a) = a := C.apply_symm_apply a
  have hFc : ContinuousAt F (C.symm a) := C.symm.continuous.continuousAt.comp
    ((he ▸ hc).comp C.continuous.continuousAt)
  have hFs : Qm ℝ ∞ F (C.symm a) := nUC hFc (by
    rw [eventually_nhdsWithin_iff]
    have ht : Tendsto C (𝓝 (C.symm a)) (𝓝 a) := by
      simpa only [he] using C.continuous.tendsto (C.symm a)
    have hf' : ∀ᶠ z in 𝓝 a, z ≠ a →
        Qm ℝ ∞ f z ∧ IsConformalMap (fderiv ℝ f z) :=
      eventually_nhdsWithin_iff.mp hf
    filter_upwards [ht.eventually hf'] with z hz hzne
    have hz' : C z ≠ a := fun h => hzne (C.injective (h.trans he.symm))
    obtain ⟨hs, hd⟩ := hz hz'
    have hD := C.symm.toContinuousLinearEquiv.hasFDerivAt.comp z
      ((hs.differentiableAt (by simp)).hasFDerivAt.comp z C.toContinuousLinearEquiv.hasFDerivAt)
    change HasFDerivAt (C.symm ∘ f ∘ C) _ z at hD
    refine ⟨C.symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp z
      (hs.comp z C.toContinuousLinearEquiv.contDiff.contDiffAt), ?_⟩
    change IsConformalMap (fderiv ℝ (C.symm ∘ f ∘ C) z)
    rw [hD.fderiv]
    exact C.symm.toLinearIsometry.isConformalMap.comp
      (hd.comp C.toLinearIsometry.isConformalMap))
  have h := C.toContinuousLinearEquiv.contDiff.contDiffAt.comp a
    (hFs.comp a C.symm.toContinuousLinearEquiv.contDiff.contDiffAt)
  change ContDiffAt ℝ ∞ (fun x => C (C.symm (f (C (C.symm x))))) a at h
  simpa only [C.apply_symm_apply] using h
theorem nUD
    (g q : RiemannianMetric 2 aZ) (H : aZ ≃ₜ aZ)
    (p : aZ)
    (hs : ∀ x ≠ p, Qo (𝓡 2) (𝓡 2) ∞ H x)
    (hc : ∀ x ≠ p, ∃ c : ℝ, 0 < c ∧ ∀ v w,
      q.inner (H x) (mfderiv (𝓡 2) (𝓡 2) H x v) (mfderiv (𝓡 2) (𝓡 2) H x w) =
        c * g.inner x v w) : Qo (𝓡 2) (𝓡 2) ∞ H p := by
  obtain ⟨Dg⟩ := enN g
  obtain ⟨Dq⟩ := enN q
  obtain ⟨e, a, l, ha, hap, he, hei, -, hl, hge⟩ :=
    kL1 g Dg p
  obtain ⟨d, b, k, hb, hbp, hd, hdi, -, hk, hqd⟩ :=
    kL1 q Dq (H p)
  have hpt : p ∈ e.target := hap ▸ e.map_source ha
  have hHt : H p ∈ d.target := hbp ▸ d.map_source hb
  let B : Plane → Plane := d.symm ∘ H ∘ e
  have nUE : e.symm p = a := by rw [← hap, e.left_inv ha]
  have sOc : B a = b := by dsimp [B]; rw [hap, ← hbp, d.left_inv hb]
  have hEa : Tendsto e (𝓝 a) (𝓝 p) := by
    simpa only [hap] using (e.continuousAt ha).tendsto
  have fEh : ∀ᶠ z in 𝓝 a, z ∈ e.source ∧ H (e z) ∈ d.target := by
    apply Filter.Eventually.and (e.open_source.mem_nhds ha)
    exact ((H.continuous.tendsto p).comp hEa).eventually (d.open_target.mem_nhds hHt)
  have sOd : H (e a) ∈ d.target := by rwa [hap]
  have hBc : ContinuousAt B a := by
    exact (d.symm.continuousAt sOd).tendsto.comp
      ((H.continuous.tendsto (e a)).comp (e.continuousAt ha).tendsto)
  have hBs : Qm ℝ ∞ B a := sOb hBc (by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [fEh] with z hz hza
    have hzp : e z ≠ p := fun h => hza (e.injOn hz.1 ha (h.trans hap.symm))
    have hes := he.contMDiffAt (e.open_source.mem_nhds hz.1)
    have hHs := hs (e z) hzp
    have hdis := hdi.contMDiffAt (d.open_target.mem_nhds hz.2)
    have hBz : Qo (𝓡 2) (𝓡 2) ∞ B z := hdis.comp z (hHs.comp z hes)
    refine ⟨contMDiffAt_iff_contDiffAt.mp hBz, ?_⟩
    obtain ⟨c, hcp, hci⟩ := hc (e z) hzp
    have jhR : d.MDifferentiable (𝓡 2) (𝓡 2) :=
      ⟨hd.mdifferentiableOn (by simp), hdi.mdifferentiableOn (by simp)⟩
    have hDB : fderiv ℝ B z = (mfderiv (𝓡 2) (𝓡 2) d.symm (H (e z))).comp
        ((mfderiv (𝓡 2) (𝓡 2) H (e z)).comp (mfderiv (𝓡 2) (𝓡 2) e z)) := by
      rw [← mfderiv_eq_fderiv]
      exact (mfderiv_comp z (hdis.mdifferentiableAt (by simp))
        ((hHs.comp z hes).mdifferentiableAt (by simp))).trans
        (congrArg _ (mfderiv_comp z (hHs.mdifferentiableAt (by simp))
          (hes.mdifferentiableAt (by simp))))
    have hchain (v : Plane) : mfderiv (𝓡 2) (𝓡 2) d (B z) (fderiv ℝ B z v) =
        mfderiv (𝓡 2) (𝓡 2) H (e z) (mfderiv (𝓡 2) (𝓡 2) e z v) := by
      rw [hDB]
      exact congrArg (fun T => T (mfderiv (𝓡 2) (𝓡 2) H (e z)
        (mfderiv (𝓡 2) (𝓡 2) e z v))) (jhR.comp_symm_deriv hz.2)
    have eIw : B z ∈ d.source := d.map_target hz.2
    apply (isConformalMap_iff (fderiv ℝ B z)).mpr
    refine ⟨c * l z / k (B z), div_pos (mul_pos hcp (hl z hz.1)) (hk _ eIw), ?_⟩
    intro v w
    have hm := hqd (B z) eIw (fderiv ℝ B z v) (fderiv ℝ B z w)
    change q.inner (d (B z))
      (mfderiv (𝓡 2) (𝓡 2) d (B z) (fderiv ℝ B z v))
      (mfderiv (𝓡 2) (𝓡 2) d (B z) (fderiv ℝ B z w)) = _ at hm
    have eIx : d (B z) = H (e z) := d.right_inv hz.2
    rw [hchain v, hchain w] at hm
    erw [eIx, hci] at hm
    change c * g.c7 e z v w = _ at hm
    erw [hge z hz.1 v w] at hm
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff (hk _ eIw).ne').mpr
    linear_combination -hm
    )
  have hBp : Qo (𝓡 2) (𝓡 2) ∞ B (e.symm p) := by
    rw [nUE]
    exact contMDiffAt_iff_contDiffAt.mpr hBs
  have hD : Qo (𝓡 2) (𝓡 2) ∞ d (B (e.symm p)) := by
    rw [nUE, sOc]
    exact hd.contMDiffAt (d.open_source.mem_nhds hb)
  have kL := hD.comp p (hBp.comp p (hei.contMDiffAt (e.open_target.mem_nhds hpt)))
  apply kL.congr_of_eventuallyEq
  filter_upwards [e.open_target.mem_nhds hpt,
    H.continuous.continuousAt (d.open_target.mem_nhds hHt)] with x hx hHx
  change H x = d (d.symm (H (e (e.symm x))))
  rw [e.right_inv hx, d.right_inv hHx]
theorem sOe
    (g q : RiemannianMetric 2 aZ) (H : aZ ≃ₜ aZ)
    (p : aZ)
    (hs : ∀ x ≠ p, Qo (𝓡 2) (𝓡 2) ∞ H x)
    (hi : ∀ x ≠ H p, Qo (𝓡 2) (𝓡 2) ∞ H.symm x)
    (hc : ∀ x ≠ p, ∃ c : ℝ, 0 < c ∧ ∀ v w,
      q.inner (H x) (mfderiv (𝓡 2) (𝓡 2) H x v) (mfderiv (𝓡 2) (𝓡 2) H x w) =
        c * g.inner x v w) :
    ∃ phi : aZ ≃ₘ⟮𝓡 2, 𝓡 2⟯ aZ, (phi : _ → _) = H := by
  have hci (x : aZ) (hx : x ≠ H p) : ∃ c : ℝ, 0 < c ∧ ∀ v w,
      g.inner (H.symm x) (mfderiv (𝓡 2) (𝓡 2) H.symm x v)
        (mfderiv (𝓡 2) (𝓡 2) H.symm x w) = c * q.inner x v w := by
    have hy : H.symm x ≠ p := fun he => hx (by rw [← he, H.apply_symm_apply])
    obtain ⟨c, hcp, hcm⟩ := hc (H.symm x) hy
    have hd := mfderiv_comp x ((hs _ hy).mdifferentiableAt (by simp))
      ((hi x hx).mdifferentiableAt (by simp))
    have heq : (H : _ → _) ∘ H.symm = id := funext H.apply_symm_apply
    rw [heq, mfderiv_id] at hd
    have hchain (v : Qf (𝓡 2) x) := congrArg (fun L => L v) hd.symm
    refine ⟨c⁻¹, inv_pos.mpr hcp, fun v w => ?_⟩
    have hm := hcm (mfderiv (𝓡 2) (𝓡 2) H.symm x v)
      (mfderiv (𝓡 2) (𝓡 2) H.symm x w)
    erw [H.apply_symm_apply, hchain v, hchain w] at hm
    change q.inner x v w = _ at hm
    rw [hm, ← mul_assoc, inv_mul_cancel₀ hcp.ne', one_mul]
  have hHs : Qh (𝓡 2) (𝓡 2) ∞ H := fun x => by
    by_cases hx : x = p
    · subst x; exact nUD g q H p hs hc
    · exact hs x hx
  have hHi : Qh (𝓡 2) (𝓡 2) ∞ H.symm := fun x => by
    by_cases hx : x = H p
    · subst x; exact nUD q g H.symm (H p) hi hci
    · exact hi x hx
  exact ⟨⟨H.toEquiv, hHs, hHi⟩, rfl⟩
end PoincareMT.q6
end
end
section
open Set Metric
open scoped Topology Manifold ContDiff ENNReal Bundle
namespace PoincareMT.RiemannianMetric
open Poincare.Riemannian.ayY
theorem sC7
    {n : ℕ} {M : Type*} [Qb M] [T3Space M]
    [Qk M] [Qd (Qa ℝ (Fin n)) M]
    [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (D : aO g)
    (hcomplete : mC g) (hsec : D.ahW) (p : M) :
    ∃ f : M → ℝ, Qj f ∧ f p = 0 ∧ (∀ x, 0 ≤ f x) ∧
      (∀ x y, |f x - f y| ≤ (g.edist x y).toReal) ∧
      (∀ r : ℝ, Qr {x | f x ≤ r}) ∧
      ∀ (curve : ℝ → M) (a b : ℝ), g.og curve (Icc a b) →
        ConvexOn ℝ (Icc a b) (f ∘ curve) := by
  let : Bundle.RiemannianBundle (Qf (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (Qa ℝ (Fin n))
      (Qf (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  let : MetricSpace M := EMetricSpace.toMetricSpace g.edist_ne_top
  have hdist (x y : M) : dist x y = (g.edist x y).toReal := rfl
  refine ⟨a7u p, (d3c p).continuous,
    kI6 p, glK p, ?_, ?_, ?_⟩
  · intro x y
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul, hdist] using
      (d3c p).dist_le_mul x y
  · intro r
    by_cases hr : 0 ≤ r
    · have hset : {x | a7u p x ≤ r} = aDP p r := by
        ext x
        exact ceu hr
      rw [hset]
      exact g.fDn D hcomplete hsec hdist p hr
    · have hset : {x | a7u p x ≤ r} = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact hr ((glK p x).trans hx)
      rw [hset]
      exact isCompact_empty
  · intro curve a b aak
    exact nQo fun ray acX _ =>
      g.e9q D hcomplete hsec hdist acX aak
end PoincareMT.RiemannianMetric
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qk M] [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
theorem nQL
    (g : RiemannianMetric n M) (D : aO g) (hc : mC g)
    {p : M} {X : (x : M) → Qf (𝓡 n) x}
    (hX : Qh (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% X)) (hp : X p = 0)
    {a : M → ℝ} (ha : Qj a) (hapos : ∀ y, y ≠ p → 0 < a y)
    (hpair : ∀ y : M, y ≠ p → ∀ γ : ℝ → M,
      g.og γ (Icc 0 (g.edist y p).toReal) → γ 0 = y →
      γ (g.edist y p).toReal = p →
      (∀ t ∈ Icc 0 (g.edist y p).toReal,
        g.cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) = 1) →
      (∀ s ∈ Icc 0 (g.edist y p).toReal, ∀ t ∈ Icc 0 (g.edist y p).toReal,
        g.edist (γ s) (γ t) = ENNReal.ofReal |s - t|) →
      g.inner y (X y) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 0 1) ≤ -a y)
    {Φ : ℝ → M → M} (hzero : ∀ x, Φ 0 x = x)
    (amZ : ∀ x, IsMIntegralCurve (I := 𝓡 n) (fun t => Φ t x) X)
    (hadd : ∀ s t x, Φ (s + t) x = Φ s (Φ t x))
    (hs : Qh (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ (Function.uncurry Φ))
    {x : M} (hxp : x ≠ p) : StrictMono (fun t => (g.edist p (Φ t x)).toReal) := by
  have hfix (t : ℝ) : Φ t p = p := by
    have he := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0)
      (hX.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp))
      (amZ p) (isMIntegralCurve_const hp) (hzero p)
    exact congrFun he t
  have aHg (t : ℝ) : Φ t x ≠ p := by
    intro he
    have wL := hadd (-t) t x
    rw [neg_add_cancel, hzero, he, hfix] at wL
    exact hxp wL
  have aak : Qh 𝓘(ℝ, ℝ) (𝓡 n) ∞ (fun t => Φ t x) :=
    hs.comp (contMDiff_id.prodMk contMDiff_const)
  intro s t hst
  obtain ⟨u, hu, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hst.le) (ha.comp aak.continuous).continuousOn
  have hκ : 0 < a (Φ u x) := hapos _ (aHg u)
  have hinc := g.sDN D hc hst.le
    (fun v _ => aak v) (fun v _ => aHg v) (κ := a (Φ u x)) (by
      intro v hv γ hγ hγ0 hγL oM sDO
      have aev : mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun t => Φ t x) v 1 = X (Φ v x) := by
        rw [(amZ x v).mfderiv]
        exact one_smul ℝ _
      rw [aev]
      exact (hpair _ (aHg v) γ hγ hγ0 hγL oM sDO).trans
        (neg_le_neg (hmin hv)))
  have hpos := mul_pos hκ (sub_pos.mpr hst)
  linarith
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
private theorem sDZ
    {f : ℝ → ℝ} {L s a : ℝ} (hL : 0 < L) (hs : 0 < s) (hsL : s ≤ L)
    (hf : ConcaveOn ℝ (Icc 0 L) f) (ha : a ≤ (f L - f 0) / L) :
    a * s ≤ f s - f 0 := by
  have h := hf.slope_anti (show (0 : ℝ) ∈ Icc 0 L from ⟨le_rfl, hL.le⟩)
    (show s ∈ Icc 0 L \ {0} from ⟨⟨hs.le, hsL⟩, ne_of_gt hs⟩)
    (show L ∈ Icc 0 L \ {0} from ⟨⟨hL.le, le_rfl⟩, ne_of_gt hL⟩) hsL
  simp only [slope_def_field, sub_zero] at h
  exact (le_div_iff₀ hs).mp (ha.trans h)
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qk M] [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
theorem sD0
    (g : RiemannianMetric n M) (D : aO g)
    (hc : mC g) (hsec : D.ahW)
    (p q z : M)
    (o8 : 0 < (g.edist z p).toReal ^ 2 - (g.edist z q).toReal ^ 2 -
      (g.edist q p).toReal ^ 2) :
    ∃ (U : Set M) (rho : M → ℝ) (κ : ℝ), IsOpen U ∧ q ∈ U ∧
      Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ rho ∧ 0 < κ ∧ p ∉ U ∧
      ∀ y ∈ U, ∀ γ : ℝ → M,
        g.og γ (Icc 0 (g.edist y p).toReal) → γ 0 = y →
        γ (g.edist y p).toReal = p →
        (∀ t ∈ Icc 0 (g.edist y p).toReal,
          g.cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) = 1) →
        (∀ s ∈ Icc 0 (g.edist y p).toReal, ∀ t ∈ Icc 0 (g.edist y p).toReal,
          g.edist (γ s) (γ t) = ENNReal.ofReal |s - t|) →
        κ ≤ mvfderiv (𝓡 n) rho y
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 0 1) := by
  let := g.toMetricSpace
  let := g.a0j hc
  have hqp : q ≠ p := by
    intro heq
    change 0 < dist z p ^ 2 - dist z q ^ 2 - dist q p ^ 2 at o8
    simp [heq] at o8
  have hLq : 0 < dist q p := dist_pos.mpr hqp
  obtain ⟨W, u, hW, hqW, hu, ayF, j4, _, _⟩ :=
    g.sDY D hc hsec p q z o8
  obtain ⟨rho, jD, heq⟩ :=
    Poincare.Manifold.cXY hW (hu.pow 2) hqW
  have kJf : rho q = dist z q ^ 2 := by
    calc
      rho q = u q ^ 2 := heq.self_of_nhds
      _ = dist z q ^ 2 := congrArg (fun b : ℝ => b ^ 2) ayF
  have arJ : ∀ᶠ y in 𝓝 q, dist z y ^ 2 ≤ rho y := by
    filter_upwards [heq, hW.mem_nhds hqW] with y hy hyW
    rw [hy]
    have hb : dist z y ≤ u y := j4 y hyW
    exact (sq_le_sq₀ dist_nonneg (dist_nonneg.trans hb)).2 hb
  let A : M → ℝ := fun y => dist z p ^ 2 - dist z y ^ 2 - dist y p ^ 2
  let a : ℝ := (A q / dist q p) / 2
  have hAq : 0 < A q := o8
  have ha : 0 < a := half_pos (div_pos hAq hLq)
  have hratio : ContinuousAt (fun y => A y / dist y p) q :=
    (continuous_const.sub ((continuous_const.dist continuous_id).pow 2) |>.sub
      ((continuous_id.dist continuous_const).pow 2)).continuousAt.div
      (continuous_id.dist continuous_const).continuousAt hLq.ne'
  have iJ : ∀ᶠ y in 𝓝 q, a < A y / dist y p ∧ dist q p / 2 < dist y p := by
    exact (hratio.eventually (eventually_gt_nhds
      (half_lt_self (div_pos hAq hLq)))).and
      ((continuous_id.dist continuous_const).continuousAt.eventually
        (eventually_gt_nhds (half_lt_self hLq)))
  obtain ⟨r₁, hr₁, hball⟩ := Metric.eventually_nhds_iff.mp (arJ.and iJ)
  let r : ℝ := min r₁ 1
  have hr : 0 < r := lt_min hr₁ zero_lt_one
  have hrr₁ : r ≤ r₁ := min_le_left _ _
  have enj : r ≤ 1 := min_le_right _ _
  obtain ⟨B, hB, cqT⟩ := D.g72 jD
    (isCompact_closedBall q (1 : ℝ))
  let s : ℝ := min (r / 4) (min (dist q p / 4) (a / (4 * (B + 1))))
  have hs : 0 < s := by dsimp only [s]; positivity
  have hsr : s ≤ r / 4 := min_le_left _ _
  have hsL : s ≤ dist q p / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hsB : s ≤ a / (4 * (B + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hBs : B * s ≤ a / 4 := by
    have hb := (le_div_iff₀ (by positivity : 0 < 4 * (B + 1))).mp hsB
    nlinarith only [hb, hs.le]
  have hdef : Qj (fun y => rho y - dist z y ^ 2) :=
    jD.continuous.sub ((continuous_const.dist continuous_id).pow 2)
  let U : Set M := Metric.ball q (r / 4) ∩
    {y | rho y - dist z y ^ 2 < a * s / 4}
  have hU : IsOpen U := Metric.isOpen_ball.inter
    (isOpen_lt hdef continuous_const)
  have hqU : q ∈ U := by
    refine ⟨Metric.mem_ball_self (by positivity), ?_⟩
    change rho q - dist z q ^ 2 < a * s / 4
    rw [kJf, sub_self]
    positivity
  have azk {y : M} (hy : y ∈ U) : y ∈ Metric.ball q r₁ := by
    exact Metric.ball_subset_ball (by linarith) hy.1
  have hpU : p ∉ U := by
    intro hp
    have hp' := (hball (azk hp)).2.2
    simp only [dist_self] at hp'
    linarith
  refine ⟨U, rho, a / 2, hU, hqU, jD, half_pos ha, hpU, ?_⟩
  intro y hy γ hγ hγ0 hγL oM hmin
  let L : ℝ := dist y p
  have g6A := (hball (azk hy)).2
  have hL : 0 < L := (half_pos hLq).trans g6A.2
  have nQQ : s ≤ L := by dsimp only [L]; linarith [g6A.2]
  have hsub : Icc (0 : ℝ) s ⊆ Icc 0 L :=
    fun t ht => ⟨ht.1, ht.2.trans nQQ⟩
  have hdist (t : ℝ) (ht : t ∈ Icc 0 s) : dist y (γ t) = t := by
    change (g.edist y (γ t)).toReal = t
    have h := congrArg ENNReal.toReal
      (hmin 0 ⟨le_rfl, hL.le⟩ t (hsub ht))
    simpa only [hγ0, zero_sub, abs_neg, abs_of_nonneg ht.1,
      ENNReal.toReal_ofReal ht.1] using h
  have g73 (t : ℝ) (ht : t ∈ Icc 0 s) : γ t ∈ Metric.ball q r := by
    have hyq : dist y q < r / 4 := hy.1
    have htri := dist_triangle (γ t) y q
    rw [dist_comm (γ t) y, hdist t ht] at htri
    change dist (γ t) q < r
    linarith [ht.2]
  have sD1 (t : ℝ) (ht : t ∈ Icc 0 s) : dist z (γ t) ^ 2 ≤ rho (γ t) :=
    (hball (Metric.ball_subset_ball hrr₁ (g73 t ht))).1
  have sD2 (t : ℝ) (ht : t ∈ Ioo 0 s) :
      D.k8 rho (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) ≤ B := by
    have aTf : t ∈ Icc 0 s := ⟨ht.1.le, ht.2.le⟩
    have hmem : γ t ∈ Metric.closedBall q 1 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball enj (g73 t aTf))
    have hunit := Real.sqrt_eq_one.mp (oM t (hsub aTf))
    have hb := cqT (γ t) hmem (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1)
    exact (le_abs_self _).trans (by simpa only [hunit, mul_one] using hb)
  have afR := D.sD3 hs.le
    isOpen_univ jD.contMDiffOn (fun t ht => hγ t (hsub ht))
    (fun _ _ => mem_univ _) (fun t ht => oM t (hsub ht)) sD2
  rw [hγ0] at afR
  have aUd := g.glQ D hc hsec z hγ oM hmin
  change ConcaveOn ℝ (Icc 0 L) (fun t => dist z (γ t) ^ 2 - t ^ 2) at aUd
  have sD4 : γ L = p := hγL
  have e9u : a * s ≤ dist z (γ s) ^ 2 - s ^ 2 - dist z y ^ 2 := by
    have ha' : a ≤ (dist z (γ L) ^ 2 - L ^ 2 -
        (dist z (γ 0) ^ 2 - (0 : ℝ) ^ 2)) / L := by
      rw [hγ0, sD4]
      simp only [zero_pow (by decide : 2 ≠ 0), sub_zero]
      have heq : dist z p ^ 2 - L ^ 2 - dist z y ^ 2 = A y := by
        dsimp only [A, L]
        ring
      rw [heq]
      exact g6A.1.le
    have h := sDZ hL hs nQQ aUd ha'
    simpa only [hγ0, zero_pow (by decide : 2 ≠ 0), sub_zero] using h
  have glR := sD1 s ⟨hs.le, le_rfl⟩
  have cGi : rho y - dist z y ^ 2 < a * s / 4 := hy.2
  have sD5 : B * s ^ 2 ≤ a * s / 4 := by
    nlinarith only [mul_le_mul_of_nonneg_right hBs hs.le]
  have dMo : 3 * a * s / 4 < rho (γ s) - rho y := by
    nlinarith only [e9u, glR, cGi, sq_nonneg s]
  by_contra aKA
  have hbad := mul_lt_mul_of_pos_left (lt_of_not_ge aKA) hs
  have glS : rho (γ s) - rho y ≤
      s * mvfderiv (𝓡 n) rho y (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 0 1) +
        B * s ^ 2 / 2 := afR
  have bp0 : rho (γ s) - rho y < 3 * a * s / 4 := by
    nlinarith only [glS, sD5, hbad, mul_pos ha hs]
  exact (not_lt_of_ge dMo.le) bp0
theorem sD6
    (g : RiemannianMetric n M) (D : aO g)
    (hc : mC g) (hsec : D.ahW)
    {o p : M} {c : ℝ}
    (oW : letI := g.toMetricSpace;
      Poincare.Riemannian.ayY.aDP o c = {p})
    {q : M} (hqp : q ≠ p) :
    ∃ (U : Set M) (rho : M → ℝ) (κ : ℝ), IsOpen U ∧ q ∈ U ∧
      ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ rho ∧ 0 < κ ∧ p ∉ U ∧
      ∀ y ∈ U, ∀ γ : ℝ → M,
        g.og γ (Icc 0 (g.edist y p).toReal) → γ 0 = y →
        γ (g.edist y p).toReal = p →
        (∀ t ∈ Icc 0 (g.edist y p).toReal,
          g.cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) = 1) →
        (∀ s ∈ Icc 0 (g.edist y p).toReal, ∀ t ∈ Icc 0 (g.edist y p).toReal,
          g.edist (γ s) (γ t) = ENNReal.ofReal |s - t|) →
        κ ≤ mvfderiv (𝓡 n) rho y
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 0 1) := by
  let := g.toMetricSpace
  obtain ⟨z, hz⟩ :=
    Poincare.Riemannian.ayY.sDU oW hqp
  exact g.sD0 D hc hsec
    p q z hz
end PoincareMT.RiemannianMetric
end
end
section
open Set Metric
open scoped Topology Manifold ContDiff ENNReal Bundle
namespace PoincareMT.RiemannianMetric
open Poincare.Riemannian.ayY
variable {n : ℕ} {M : Type*} [MetricSpace M] [T3Space M]
  [Qk M] [NoncompactSpace M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem sDD
    (g : RiemannianMetric n M) (D : aO g)
    (hcomplete : mC g) (hsec : D.ahW)
    (hdist : ∀ x y : M, dist x y = (g.edist x y).toReal)
    (p : M) {c : ℝ} (hc : 0 < c) :
    let K := aDP p c
    ∃ R : ℝ, 0 < R ∧
      let S := {x ∈ K | R ≤ infDist x Kᶜ}
      S.Nonempty ∧ IsCompact S ∧
      (∀ x ∈ K, infDist x Kᶜ ≤ R) ∧
      (∀ s : ℝ, R < s → {x ∈ K | s ≤ infDist x Kᶜ} = ∅) ∧
      interior S = ∅ ∧ S = aDP p (c - R) ∧
      ∀ (curve : ℝ → M) (a b : ℝ), g.og curve (Icc a b) →
        curve a ∈ S → curve b ∈ S → MapsTo curve (Icc a b) S := by
  let : ProperSpace M := g.e9s hcomplete hdist
  let K := aDP p c
  have hK : IsCompact K :=
    g.fDn D hcomplete hsec hdist p hc.le
  have hp : p ∈ K := e9o p c (by
    simpa only [mem_closedBall, dist_self] using hc.le)
  have hcompl : Kᶜ.Nonempty := nonempty_compl.mpr hK.ne_univ
  have ahb : 0 < infDist p Kᶜ := by
    apply hc.trans_le
    apply (le_infDist hcompl).2
    intro y hy
    by_contra h
    apply hy
    apply e9o p c
    simpa only [mem_closedBall, dist_comm] using (not_le.mp h).le
  obtain ⟨R, hR, hne, hcompact, hmax, hempty⟩ :=
    sEc hK hp ahb
  have aDQ := g.g7V hcomplete hdist
  have hshift : {x ∈ K | R ≤ infDist x Kᶜ} = aDP p (c - R) :=
    nQj aDQ p c hcompl hR.le
  refine ⟨R, hR, hne, hcompact, hmax, hempty,
    sEd aDQ hcompl hR hmax, hshift, ?_⟩
  intro curve a b ow ha hb
  rw [hshift] at ha hb ⊢
  exact glH
    (fun ray acX _ => g.e9q
      D hcomplete hsec hdist acX ow) ha hb
end PoincareMT.RiemannianMetric
namespace PoincareMT.RiemannianMetric
open Poincare.Riemannian.ayY
end PoincareMT.RiemannianMetric
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem sVw (D : aO g)
    {u : M → ℝ}
    (acM : ∀ (K : Set M), Qr K → ∀ φ : M → ℝ,
      Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ →
      (∀ x ∈ K, D.laplacian φ x < 0) →
      (∀ x ∈ K, x ∉ interior K → u x ≤ φ x) → ∀ x ∈ K, u x ≤ φ x)
    {φ : M → ℝ} (hφ : Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ)
    {x : M} (hmax : IsLocalMax (fun y => u y - φ y) x) :
    0 ≤ D.laplacian φ x := by
  by_contra aKA
  have hneg : D.laplacian φ x < 0 := lt_of_not_ge aKA
  have bV1 : ∀ᶠ y in 𝓝 x, D.laplacian φ y < 0 :=
    (D.bir hφ).continuousAt.eventually (Iio_mem_nhds hneg)
  obtain ⟨χ, _, nXr⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 n) x).mem_iff.mp
      (inter_mem hmax bV1)
  have hxK : x ∈ tsupport (χ : M → ℝ) := subset_closure χ.c_mem_support
  obtain ⟨q, hq, c7X⟩ := χ.hasCompactSupport.isCompact.exists_isMaxOn ⟨x, hxK⟩
    (D.bir hφ).continuousOn
  have dxX := (nXr hq).2
  change D.laplacian φ q < 0 at dxX
  obtain ⟨C₀, hC₀⟩ := χ.hasCompactSupport.isCompact.bddAbove_image
    (D.bir χ.contMDiff).abs.continuousOn
  let C := max 1 C₀
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let A := -(D.laplacian φ q) / 2
  have hA : 0 < A := by dsimp [A]; linarith
  let δ := A / C
  have hδ : 0 < δ := div_pos hA hC
  have hδC : δ * C = A := div_mul_cancel₀ _ hC.ne'
  let ψ := fun y => (u x - φ x) + φ y - δ * χ y
  have hshift : Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun y => (u x - φ x) + φ y) := contMDiff_const.add hφ
  have jg : Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun y => δ * χ y) := contMDiff_const.mul χ.contMDiff
  have hψ : Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ ψ :=
    hshift.sub jg
  have kNE : ∀ y ∈ tsupport (χ : M → ℝ), D.laplacian ψ y < 0 := by
    intro y hy
    have c7Y : |D.laplacian (χ : M → ℝ) y| ≤ C :=
      (hC₀ (mem_image_of_mem _ hy)).trans (le_max_right _ _)
    have jG : -C ≤ D.laplacian (χ : M → ℝ) y := (abs_le.mp c7Y).1
    have hmul := mul_le_mul_of_nonneg_left jG hδ.le
    have nXs := c7X hy
    change D.laplacian φ y ≤ D.laplacian φ q at nXs
    change D.laplacian (fun z => (u x - φ x) + φ z - δ * χ z) y < 0
    rw [D.laplacian_sub hshift jg, D.eob (hφ y),
      D.beZ]
    dsimp [A] at hδC
    nlinarith
  have fq : ∀ y ∈ tsupport (χ : M → ℝ),
      y ∉ interior (tsupport (χ : M → ℝ)) → u y ≤ ψ y := by
    intro y hy hnot
    have hzero : χ y = 0 := by
      by_contra hne
      have hs : y ∈ Function.support (χ : M → ℝ) := hne
      exact hnot (interior_maximal subset_closure χ.isOpen_support hs)
    have kS := (nXr hy).1
    change u y - φ y ≤ u x - φ x at kS
    dsimp [ψ]
    rw [hzero, mul_zero, sub_zero]
    linarith
  have h := acM _ χ.hasCompactSupport.isCompact ψ hψ kNE fq x hxK
  dsimp [ψ] at h
  rw [χ.eq_one] at h
  linarith
end PoincareMT.aO
namespace PoincareMT.RiemannianMetric
variable {m : ℕ} {M : Type*} [Qb M] [T3Space M] [Qk M]
  [Qd (Qa ℝ (Fin (m + 1))) M]
  [Qe (𝓡 (m + 1)) ∞ M]
theorem sVx
    (g : RiemannianMetric (m + 1) M) (D : aO g)
    (hm : 0 < m) (hcomplete : mC g)
    (m5 : ∀ y : M, ∀ v : Qf (𝓡 (m + 1)) y,
      0 ≤ D.e4 y v v)
    {γ : ℝ → M}
    (hγ : ∀ s t : ℝ, g.edist (γ s) (γ t) = ENNReal.ofReal |s - t|)
    {φ : M → ℝ} (hφ : Qh (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ φ)
    {x : M}
    (hmax : IsLocalMax
      (fun y => g.aiH γ y + g.aiH (fun s => γ (-s)) y - φ y) x) :
    0 ≤ D.laplacian φ x := by
  apply D.sVw
    (u := fun y => g.aiH γ y + g.aiH (fun s => γ (-s)) y)
    (fun K hK φ hφ ab7 fq =>
      g.sVy D hm hcomplete m5
        hγ hK hφ ab7 fq) hφ hmax
end PoincareMT.RiemannianMetric
end
end
section
open Set VectorField
open scoped Manifold ContDiff Bundle Matrix
open Poincare.Topology.Plane.Triangles
namespace PoincareMT.Topology.Surface
variable {S : Type*} [Qb S]
  [Qd (Qa ℝ (Fin 2)) S] [Qe (𝓡 2) ∞ S]
theorem s9k
    (F : Ql (Qa ℝ (Fin 2)) S)
    (b : AffineBasis (Fin 3) ℝ (Qa ℝ (Fin 2)))
    (hF : Qg (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qg (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hsource : convexHull ℝ (range b) ⊆ F.source)
    (g : RiemannianMetric 2 S)
    (Q : RiemannianMetric.a5j g (awf F b)) :
    0 < g.bV2 (F (b 0)) (Q.first (F (b 0))) (Q.second (F (b 0)))
      (anp F b 0 1) (anp F b 0 2) := by
  have hpoint : F (b 0) ∈ (awf F b).source := by
    rw [c8k]
    exact F.map_source (hsource (subset_convexHull ℝ (range b) (mem_range_self 0)))
  rw [gpi F b hF hFi hsource,
    gpi F b hF hFi hsource]
  change 0 < g.bV2 (F (b 0)) (Q.first (F (b 0))) (Q.second (F (b 0)))
    (mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) (awf F b)
      (fun _ => ((1, 0) : ℝ × ℝ) - (0, 0)) (F (b 0)))
    (mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) (awf F b)
      (fun _ => ((0, 1) : ℝ × ℝ) - (0, 0)) (F (b 0)))
  simp only [show ((0, 0) : ℝ × ℝ) = 0 from rfl, sub_zero]
  exact Q.positive _ hpoint
section Rectangle
end Rectangle
namespace bCf
end bCf
end PoincareMT.Topology.Surface
end
section
open Set VectorField
open scoped Manifold ContDiff Bundle
open Poincare.Topology.Plane.Triangles
namespace PoincareMT.Topology.Surface.aeO.aqm
variable {S : Type*} [Qb S]
  [Qd (Qa ℝ (Fin 2)) S] [Qe (𝓡 2) ∞ S]
  {r : S → ℝ} {p : S} {P : aeO r p} {x : Bool × Bool → S}
  (B : aqm P x)
theorem hoe (i : Bool × Bool) :
    B.coordinates i (afS B.iO 0) = p := by
  have h := B.c8l i 0 (by simp)
  rw [B.amf] at h
  have hz : P.aBb i (0, 0) = p := P.c8m i
  simpa [Function.comp_def, adz, hz] using h
theorem n2H (i : Bool × Bool) (k : Fin 3) :
    anp (B.coordinates i) (afS B.iO)
        (k.succAbove 0) (k.succAbove 1) =
      mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) ((B.face i).boundary k).map (Icc (0 : ℝ) 1) 0 1 := by
  rw [kQr _ _
    (B.bLd i) (B.aVt i), B.amf]
  have aak : (fun t : ℝ => B.coordinates i
      (AffineMap.lineMap (afS B.iO (k.succAbove 0))
        (afS B.iO (k.succAbove 1)) t)) =
      B.coordinates i ∘ adz
        (afS B.iO (k.succAbove 0))
        (afS B.iO (k.succAbove 1)) := by
    funext t
    simp only [Function.comp_apply, adz, AffineMap.lineMap_apply,
      vsub_eq_sub, vadd_eq_add, add_comm]
  rw [aak]
  rfl
theorem s7p (g : RiemannianMetric 2 S) (i : Bool × Bool) :
    au8 g (B.coordinates i) (afS B.iO) 0 =
      g.agT p
        (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) ((B.face i).boundary 2).map (Icc (0 : ℝ) 1) 0 1)
        (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) ((B.face i).boundary 1).map (Icc (0 : ℝ) 1) 0 1) := by
  have fO := B.n2H i 2
  have kJ := B.n2H i 1
  change anp (B.coordinates i) (afS B.iO) 0 1 = _
    at fO
  change anp (B.coordinates i) (afS B.iO) 0 2 = _
    at kJ
  unfold au8
  change g.agT (B.coordinates i (afS B.iO 0))
    (anp (B.coordinates i) (afS B.iO) 0 1)
    (anp (B.coordinates i) (afS B.iO) 0 2) = _
  dsimp only [TangentSpace] at fO kJ ⊢
  rw [fO, kJ, B.hoe]
theorem s7q (g : RiemannianMetric 2 S) :
    (∑ i : Bool, ∑ j : Bool,
      au8 g (B.coordinates (i, j)) (afS B.iO) 0) =
      2 * Real.pi := by
  simp_rw [B.s7p]
  exact B.s7r g
end PoincareMT.Topology.Surface.aeO.aqm
end
section
open Set
open scoped Manifold ContDiff Bundle Matrix
noncomputable section
open Classical
namespace PoincareMT.Topology.Surface
variable {S : Type*} [Qb S]
  [Qd (Qa ℝ (Fin 2)) S] [Qe (𝓡 2) ∞ S]
theorem kRg (g : RiemannianMetric 2 S)
    (F : Ql (Qa ℝ (Fin 2)) S)
    (b : AffineBasis (Fin 3) ℝ (Qa ℝ (Fin 2)))
    (e : Fin 3 ≃ Fin 3) (x : S) :
    (∑ k : Fin 3, if F (b.reindex e k) = x then
      au8 g F (b.reindex e) k else 0) =
      ∑ k : Fin 3, if F (b k) = x then au8 g F b k else 0 := by
  simp only [jlY, AffineBasis.reindex_apply]
  exact e.symm.sum_comp (fun k => if F (b k) = x then au8 g F b k else 0)
theorem tb3 (g : RiemannianMetric 2 S)
    (F : Ql (Qa ℝ (Fin 2)) S)
    (b : AffineBasis (Fin 3) ℝ (Qa ℝ (Fin 2)))
    (hF : Qg (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qg (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hb : convexHull ℝ (range b) ⊆ F.source)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (x : S) :
    (∑ i : Bool, ∑ k : Fin 3,
      if F (c8q b ht i k) = x then
        au8 g F (c8q b ht i) k else 0) =
      (∑ k : Fin 3, if F (b k) = x then au8 g F b k else 0) +
        if F (AffineMap.lineMap (b 1) (b 2) t) = x then Real.pi else 0 := by
  classical
  obtain ⟨h0, hq⟩ := tbl g F b hF hFi hb ht
  obtain ⟨h1, h2⟩ := tbm g F b hF hb ht
  simp only [Fintype.sum_bool, Fin.sum_univ_three, kQ9,
    Bool.false_eq_true, if_false, if_true, Matrix.cons_val]
  split_ifs <;> linarith only [h0, hq, h1, h2]
end PoincareMT.Topology.Surface
end
end
section
noncomputable section
open Set Metric Function TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
open Poincare.Geometry.Manifold.ahV
private abbrev E2 := Qa Real (Fin 2)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : Qa Real (Fin 3)) 1
local notation "Iprod" => ModelWithCorners.prod (𝓡 1) 𝓘(Real, Real)
theorem zSg
    {h : S2 → Real} (hh : Qh (𝓡 2) 𝓘(Real, Real) ∞ h)
    {a b : Real} (hab : a ≤ b)
    (l7 : ∀ p : S2, h p ∈ Icc a b →
      mfderiv (𝓡 2) 𝓘(Real, Real) h p ≠ 0)
    (acR : IsConnected (h ⁻¹' {a})) : IsConnected (h ⁻¹' Icc a b) := by
  obtain ⟨U, _, _, _, kL, hreg, V, δ, Φ, hV, mqz, _, hδ,
    hΦ, _, _, ao2⟩ :=
    f2X hh hab l7
  let := ahu hh U hreg 1 a
  let B : Set (Real × S2) := Icc (0 : Real) (b - a) ×ˢ (h ⁻¹' {a})
  have cDu : IsConnected B :=
    (isConnected_Icc (sub_nonneg.mpr hab)).prod acR
  have hBsub : B ⊆ Ioo (-δ) (b - a + δ) ×ˢ V := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    refine ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, mqz ?_⟩
    exact ⟨(inter_eq_right.mp (kL a ⟨le_rfl, hab⟩)) hx, hx⟩
  have himage : Φ '' B = h ⁻¹' Icc a b := by
    ext y
    constructor
    · rintro ⟨⟨t, x⟩, ⟨ht, hx⟩, rfl⟩
      have hat : a + t ∈ Icc a b := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      let := ahu hh U hreg 1 (a + t)
      obtain ⟨et, het⟩ := ao2 (a + t) hat
      let xa : akZ h U a :=
        ⟨⟨x, (inter_eq_right.mp (kL a ⟨le_rfl, hab⟩)) hx⟩, hx⟩
      have an1 : Φ (t, x) = aai h U (a + t) (et xa) := by
        simpa only [add_sub_cancel_left, aai, xa] using (het xa).symm
      change h (Φ (t, x)) ∈ Icc a b
      rw [an1, show h (aai h U (a + t) (et xa)) = a + t from (et xa).property]
      exact hat
    · intro hy
      let := ahu hh U hreg 1 (h y)
      obtain ⟨et, het⟩ := ao2 (h y) hy
      let yt : akZ h U (h y) :=
        ⟨⟨y, (inter_eq_right.mp (kL (h y) hy)) rfl⟩, rfl⟩
      let xa := et.symm yt
      refine ⟨(h y - a, aai h U a xa),
        ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, xa.property⟩, ?_⟩
      rw [← het xa, show xa = et.symm yt from rfl, et.apply_symm_apply]
      rfl
  rw [← himage]
  exact cDu.image Φ (hΦ.continuousOn.mono hBsub)
theorem qxq
    {h : S2 → Real} (hh : Qh (𝓡 2) 𝓘(Real, Real) ∞ h)
    (d : Ql E2 S2) (hds : closedBall 0 1 ⊆ d.source)
    {p : S2} (hp : p ∈ d '' closedBall 0 1) {b : Real} (hpb : h p < b)
    (fq : ∀ x ∈ sphere (0 : E2) 1, h (d x) = b)
    (hunique : ∀ x ∈ d '' closedBall 0 1,
      mfderiv (𝓡 2) 𝓘(Real, Real) h x = 0 → x = p)
    (habove : ∀ x ∉ d '' closedBall 0 1, b < h x)
    (e : Ql E2 S2) (he0 : 0 ∈ e.source) (hep : e 0 = p)
    (zF : ∀ x ∈ e.source, h (e x) = h p + ‖x‖ ^ 2) :
    ∃ R : Real, 0 < R ∧ h p + R ^ 2 < b ∧
      closedBall (0 : E2) R ⊆ e.source ∧
      ∀ r ∈ Ioc (0 : Real) R,
        ∃ δ : Real, 0 < δ ∧ ∃ F : Ql (S1 × Real) S2,
          F.source = univ ×ˢ Ioo (h p + r ^ 2 - δ) (b + δ) ∧
          Qg Iprod (𝓡 2) ∞ F F.source ∧
          Qg (𝓡 2) Iprod ∞ F.symm F.target ∧
          (∀ q t, t ∈ Ioo (h p + r ^ 2 - δ) (b + δ) → h (F (q, t)) = t) ∧
          range (fun q : S1 => F (q, h p + r ^ 2)) = e '' sphere (0 : E2) r ∧
          F '' (univ ×ˢ Icc (h p + r ^ 2) b) =
            (d '' closedBall 0 1) \ (e '' ball (0 : E2) r) ∧
          d '' closedBall 0 1 =
            e '' closedBall (0 : E2) r ∪ F '' (univ ×ˢ Icc (h p + r ^ 2) b) := by
  obtain ⟨_, hbounds, _, _⟩ :=
    eAs hh d hds hp hpb fq hunique
  obtain ⟨R, hR, hRb, hRs, _, j8p⟩ :=
    qyN hh d hds hp hpb fq hunique
      e he0 hep zF
  refine ⟨R, hR, hRb, hRs, ?_⟩
  intro r hr
  let a := h p + r ^ 2
  have hpa : h p < a := by dsimp [a]; nlinarith [sq_pos_of_pos hr.1]
  have hab : a < b := by
    have := (sq_le_sq₀ hr.1.le hR.le).mpr hr.2
    dsimp [a]
    linarith
  obtain ⟨hclosed, hopen, agL⟩ := j8p r hr
  have hbelow {x : S2} (hx : h x ≤ b) : x ∈ d '' closedBall 0 1 := by
    by_contra hxK
    exact (habove x hxK).not_ge hx
  have oW : h ⁻¹' {a} = e '' sphere (0 : E2) r := by
    rw [agL]
    apply (inter_eq_right.mpr ?_).symm
    intro x hx
    exact hbelow (show h x ≤ b by change h x = a at hx; rw [hx]; exact hab.le)
  have mwn : IsConnected (h ⁻¹' {a}) := by
    rw [oW]
    exact (isConnected_sphere (by simp [← Module.finrank_eq_rank, E2]) (0 : E2) hr.1.le).image
      e (e.continuousOn.mono (sphere_subset_closedBall.trans
        ((closedBall_subset_closedBall hr.2).trans hRs)))
  have l7 (x : S2) (hx : h x ∈ Icc a b) :
      mfderiv (𝓡 2) 𝓘(Real, Real) h x ≠ 0 := by
    intro aqb
    have hxp := hunique x (hbelow hx.2) aqb
    subst x
    exact hpa.not_ge hx.1
  have mwo := zSg hh hab.le l7 mwn
  obtain ⟨q, hq⟩ := mwn.nonempty
  have hqa : h q = a := hq
  obtain ⟨δ, hδ, F, hFs, hF, hFi, ju, hcenter, sW⟩ :=
    iIH hh hab l7 q hqa
  rw [mwn.isPreconnected.connectedComponentIn hq, oW] at hcenter
  rw [mwo.isPreconnected.connectedComponentIn
    (show q ∈ h ⁻¹' Icc a b by rw [mem_preimage, hqa]; exact ⟨le_rfl, hab.le⟩)] at sW
  have iCQ : h ⁻¹' Icc a b = (d '' closedBall 0 1) \ (e '' ball (0 : E2) r) := by
    rw [hopen]
    ext x
    constructor
    · intro hx
      exact ⟨hbelow hx.2, fun hlt => (not_lt_of_ge hx.1) hlt.2⟩
    · rintro ⟨hx, hxnot⟩
      exact ⟨le_of_not_gt (fun hlt => hxnot ⟨hx, hlt⟩), (hbounds x hx).2⟩
  refine ⟨δ, hδ, F, hFs, hF, hFi, ju, hcenter, sW.trans iCQ, ?_⟩
  rw [sW, hclosed]
  ext x
  constructor
  · intro hx
    by_cases hxa : h x ≤ a
    · exact Or.inl ⟨hx, hxa⟩
    · exact Or.inr ⟨(lt_of_not_ge hxa).le, (hbounds x hx).2⟩
  · rintro (⟨hx, _⟩ | hx)
    · exact hx
    · exact hbelow hx.2
end Poincare.Manifold.kG
end
end
section
noncomputable section
open Set Metric Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.ahp
private abbrev E2 := Qa Real (Fin 2)
private abbrev S2 := sphere (0 : Qa Real (Fin 3)) 1
theorem qvJ
    {h : S2 → Real} (hh : ContMDiff (𝓡 2) 𝓘(Real, Real) ∞ h)
    {p : S2} (hunique : ∀ q, h q = h p →
      mfderiv (𝓡 2) 𝓘(Real, Real) h q = 0 → q = p)
    (e : OpenPartialHomeomorph E2 S2) (he0 : 0 ∈ e.source) (hep : e 0 = p)
    (he : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e e.source)
    (hei : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e.symm e.target)
    (zF : ∀ x ∈ e.source, h (e x) = h p - x 0 ^ 2 + x 1 ^ 2)
    {r : Real} (hr : 0 < r) (hrs : agC r ⊆ e.source) :
    let K := connectedComponentIn (h ⁻¹' {h p}) p \ e '' aiU r
    ∃ H : S2 → Real, ContMDiff (𝓡 2) 𝓘(Real, Real) ∞ H ∧
      (∀ q, H q = h p → mfderiv (𝓡 2) 𝓘(Real, Real) H q ≠ 0) ∧
      (∀ q ∈ K, H =ᶠ[𝓝 q] h) ∧ K ⊆ H ⁻¹' {h p} ∧
      ∀ q ∈ K, ∃ (γ : Real → S2) (a b : Real) (z : S2),
        ContMDiff 𝓘(Real, Real) (𝓡 2) ∞ γ ∧ Topology.IsEmbedding γ ∧
        (∀ t, Function.Injective (mfderiv 𝓘(Real, Real) (𝓡 2) γ t)) ∧
        a < b ∧ γ '' Icc a b = connectedComponentIn K q ∧ z ∉ K ∧
        range γ = connectedComponentIn (H ⁻¹' {h p}) q \ {z} := by
  let K := connectedComponentIn (h ⁻¹' {h p}) p \ e '' aiU r
  obtain ⟨_, _, hK, _, _, _⟩ :=
    iIU hh hunique e he0 hep zF hr hrs
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨H, hH, hreg, acP, hKL, kZ⟩ :=
    zLl hh hunique e he0 hep he hei zF hr hrs
  refine ⟨H, hH, hreg, acP, hKL, ?_⟩
  intro q hq
  obtain ⟨hn, z, hz, hzK⟩ := kZ q hq
  have hJ : IsCompact (connectedComponentIn K q) := by
    rw [connectedComponentIn_eq_image hq]
    exact isClosed_connectedComponent.isCompact.image continuous_subtype_val
  obtain ⟨f, hf, hfi, hfd, hfr⟩ :=
    f3c hH (h p) hreg q (hKL hq)
  have hJr : connectedComponentIn K q ⊆ range f := by
    rw [hfr]
    exact connectedComponentIn_mono q hKL
  obtain ⟨γ, a, b, hγ, _, hγd, _, hγJ, hab, _, hγe, hγr⟩ :=
    Poincare.Geometry.Manifold.Circle.so0
      hf hfi hfd hJ (isConnected_connectedComponentIn_iff.mpr hq) hJr
      (hfr ▸ hz) (fun hzJ => hzK (connectedComponentIn_subset K q hzJ))
  exact ⟨γ, a, b, z, hγ, hγe, hγd, hab hn, hγJ, hzK, hfr ▸ hγr⟩
end Poincare.Manifold.kG.ahp
end
end
section
noncomputable section
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Saddle.Nested
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
private instance : Fact (Module.finrank Real E3 = 2 + 1) := ⟨by simp⟩
def eAh (q : E2) : E3 := vector (q 0) (q 1) (b7r q)
theorem zKT : ContDiff Real ∞ eAh := by
  apply (contDiff_piLp 2).mpr
  intro i
  fin_cases i
  · change ContDiff Real ∞ (fun q : E2 => q 0)
    fun_prop
  · change ContDiff Real ∞ (fun q : E2 => q 1)
    fun_prop
  · change ContDiff Real ∞ b7r
    unfold b7r
    fun_prop
theorem qvr {q : E2} (hq : q ∈ eAi) :
    eAh q ∈ sphere (0 : E3) 1 := by
  have hn : ‖eAh q‖^2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, eAh,
      c3L, drX, cKR]
    rw [← bBd]
    exact hq
  rw [mem_sphere_zero_iff_norm]
  nlinarith [norm_nonneg (eAh q)]
private def muh : S2 := ⟨EuclideanSpace.single 0 1, by simp⟩
def j7t (q : E2) : S2 :=
  Plane.aNj muh (eAh q)
theorem qvs {q : E2} (hq : q ∈ eAi) :
    (j7t q : E3) = eAh q :=
  congrArg Subtype.val (Plane.cDd muh
    ⟨eAh q, qvr hq⟩)
theorem zKU : Qg (𝓡 2) (𝓡 2) ∞ j7t eAi := by
  apply (Plane.eeD (n := 2) (m := ∞) muh).comp
    zKT.contMDiff.contMDiffOn
  intro q hq
  exact ne_zero_of_mem_unit_sphere ⟨eAh q, qvr hq⟩
theorem zKV : j7t '' eAi = height ⁻¹' {13 / 10} := by
  apply Subset.antisymm
  · rintro p ⟨q, hq, rfl⟩
    change height (j7t q) = 13 / 10
    rw [bga, qvs hq]
    simp only [eAh, c3L, drX, cKR]
    dsimp [b7r]
    ring
  · intro p hp
    change height p = 13 / 10 at hp
    let q : E2 := WithLp.toLp 2 ![(p : E3) 0, (p : E3) 1]
    have hq₀ : q 0 = (p : E3) 0 := rfl
    have hq₁ : q 1 = (p : E3) 1 := rfl
    have hq₂ : b7r q = (p : E3) 2 := by
      rw [bga] at hp
      dsimp [b7r]
      rw [hq₀, hq₁]
      linarith
    have hq : q ∈ eAi := by
      change ‖q‖^2 + (b7r q)^2 = 1
      rw [bBd, hq₀, hq₁, hq₂]
      have hn := EuclideanSpace.norm_sq_eq (p : E3)
      simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at hn
      exact hn.symm
    refine ⟨q, hq, ?_⟩
    apply Subtype.ext
    rw [qvs hq]
    ext i
    fin_cases i
    · exact hq₀
    · exact hq₁
    · exact hq₂
theorem mrw : IsConnected (height ⁻¹' {(13 / 10 : Real)}) := by
  rw [← zKV]
  exact zKW.image _ zKU.continuousOn
theorem zKI :
    ∃ γ : S1 → S2,
      Qh (𝓡 1) (𝓡 2) ∞ γ ∧ Function.Injective γ ∧
      (∀ p, Function.Injective (mfderiv (𝓡 1) (𝓡 2) γ p)) ∧
      range γ = height ⁻¹' {(13 / 10 : Real)} := by
  obtain ⟨p, hp⟩ := mrw.nonempty
  obtain ⟨γ, hγ, hinj, hder, hrange⟩ := f3c
    bYb (13 / 10) (fun p hp => zKS p (Or.inr hp)) p hp
  refine ⟨γ, hγ, hinj, hder, ?_⟩
  rw [hrange]
  exact Subset.antisymm (connectedComponentIn_subset _ _)
    (mrw.isPreconnected.subset_connectedComponentIn hp subset_rfl)
end Poincare.Manifold.kG.Saddle.Nested
end
end
