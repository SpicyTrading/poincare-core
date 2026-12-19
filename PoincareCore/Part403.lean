/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part394
import PoincareCore.Part395
import PoincareCore.Part396
import PoincareCore.Part366
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Topology BigOperators
open Poincare.Analysis.Calculus
universe u
namespace PoincareMT.je
open nD
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
private noncomputable def fYI (i l : Fin 3) :
    (E₃ →L[ℝ] E₃ →L[ℝ] ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin 3) ℝ l)).comp
    (ContinuousLinearMap.apply ℝ (E₃ →L[ℝ] ℝ) (EuclideanSpace.basisFun (Fin 3) ℝ i))
variable {V : aew.{u}} {J : Set ℝ}
  (G : ab9 V J)
private local instance : TopologicalSpace G.limit.carrier.carrier :=
  G.limit.carrier.topologicalSpace
private local instance : ChartedSpace E₃ G.limit.carrier.carrier := G.limit.carrier.chartedSpace
private local instance : IsManifold (𝓡 3) ∞ G.limit.carrier.carrier := G.limit.carrier.isManifold
private local instance : T2Space G.limit.carrier.carrier := G.limit.carrier.t2Space
private theorem xQ3
    (k : ℕ) (N : d9 (G.limit.flow.metric 0)) (q : aZ)
    (z : ℝ) (a : G.limit.rS.carrier) {s : ℝ}
    (hs : s ∈ Icc (-G.exhaustion.time k) 0) {x : E₃}
    (hx : x 2 + z ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (ha : N.bhF q z x ∈ (extChartAt (𝓡 3) a).source)
    (i l : Fin 3) :
    let phi := N.bhF q z
    let f := (extChartAt (𝓡 3) a) ∘ phi
    vh
        (avJ (G.embedding k) N.cO s)
        (chartAt E₂ q) (a4y x + (0, z)) i l -
      vh
        (oP (G.limit.flow.metric s) N.cO)
        (chartAt E₂ q) (a4y x + (0, z)) i l =
      ((bJp (G.embedding k) a s (f x) -
          bJq G.limit a s (f x)).bilinearComp
        (fderiv ℝ f x) (fderiv ℝ f x))
          (EuclideanSpace.basisFun (Fin 3) ℝ i)
          (EuclideanSpace.basisFun (Fin 3) ℝ l) := by
  dsimp only
  have jw := (N.cnp q z hx).mdifferentiableAt (by simp)
  have hb := jO4 (G.embedding k) a hs jw ha
    (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ l)
  have hl := jO5 a s jw ha
    (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ l)
  have hsource := N.eTS ((G.embedding k).abL s hs)
    q z hx i l
  have abE := N.eTS
    (fun y v w => (G.limit.flow.metric s).inner y v w) q z hx i l
  have yA := congrArg₂ (fun v w : ℝ => v - w) hb hl
  simp only [ContinuousLinearMap.bilinearComp_apply, sub_apply] at yA ⊢
  simp only [avJ, dif_pos hs]
  exact (congrArg₂ (fun v w : ℝ => v - w) hsource abE).trans yA.symm
theorem xQN
    (P : alX.{u}) (N : d9 (G.limit.flow.metric 0))
    (m : ℕ) (hm : m ≤ Nat.floor N.epsilon⁻¹)
    {aYd : Set ℝ} (bMF : IsCompact aYd) (hKJ : aYd ⊆ J)
    (a : G.limit.rS.carrier) {H : Set E₃} (hH : IsCompact H)
    (hHt : H ⊆ (extChartAt (𝓡 3) a).target) {rho : ℝ} (jD : 0 < rho) :
    ∀ᶠ k in atTop, aYd ⊆ Icc (-G.exhaustion.time k) 0 ∧
      ∀ s ∈ aYd, ∀ (q : aZ) (z : ℝ),
        z ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ →
        N.cO (q, z) ∈ (extChartAt (𝓡 3) a).source →
        (extChartAt (𝓡 3) a) (N.cO (q, z)) ∈ H →
        ∀ j ≤ m, ∀ i l : Fin 3,
          ‖iteratedFDeriv ℝ j (fun y =>
            vh
                (avJ (G.embedding k) N.cO s)
                (chartAt E₂ q) y i l -
              vh
                (oP (G.limit.flow.metric s) N.cO)
                (chartAt E₂ q) y i l) (0, z)‖ < rho := by
  classical
  let c := extChartAt (𝓡 3) a
  obtain ⟨D, hD, bfd⟩ := Proofs.je.ivW
    N m hm a hH hHt
  choose B hB hbound using fun j : Fin (m + 1) =>
    dEs (E := E₃) (F := E₃) (G := ℝ) j hD
  let B0 : ℝ := ∑ j : Fin (m + 1), B j
  let E0 : ℝ := ∑ il : Fin 3 × Fin 3, ‖fYI il.1 il.2‖
  let L0 : ℝ := max 1 ‖bTT‖
  have hB0 : 0 ≤ B0 := Finset.sum_nonneg fun j _ => hB j
  have hE0 : 0 ≤ E0 := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hL0 : 1 ≤ L0 := le_max_left _ _
  let A0 := E0 * B0 * L0 ^ m
  have hA0 : 0 ≤ A0 := mul_nonneg (mul_nonneg hE0 hB0)
    (pow_nonneg (zero_le_one.trans hL0) _)
  let eta := rho / (A0 + 1)
  have jh : 0 < eta := div_pos jD (by positivity)
  have cQ : A0 * eta < rho := by
    have hh : (A0 + 1) * eta = rho := by dsimp only [eta]; field_simp
    nlinarith
  have htail : ∀ᶠ k in atTop, ∀ j : Fin (m + 1),
      aYd ⊆ Icc (-G.exhaustion.time k) 0 ∧
      c.symm '' H ⊆ G.exhaustion.space k ∧
      ∀ s ∈ aYd, ∀ x ∈ H,
        ContDiffAt ℝ ∞ (bJp (G.embedding k) a s) x ∧
        ContDiffAt ℝ ∞ (bJq G.limit a s) x ∧
        ‖iteratedFDeriv ℝ (j : ℕ) (bJp (G.embedding k) a s) x -
          iteratedFDeriv ℝ (j : ℕ) (bJq G.limit a s) x‖ < eta := by
    apply Filter.eventually_all.mpr
    intro j
    exact xQs G P a j bMF hKJ hH hHt jh
  filter_upwards [htail] with k hk
  have hk0 := hk ⟨0, Nat.succ_pos m⟩
  refine ⟨hk0.1, ?_⟩
  intro s hs q z hz hsource hcenter j hj i l
  let phi := N.bhF q z
  let f := c ∘ phi
  let T : E₃ → E₃ →L[ℝ] E₃ →L[ℝ] ℝ := fun y =>
    bJp (G.embedding k) a s y - bJq G.limit a s y
  have aW0 : phi 0 = N.cO (q, z) :=
    congrArg N.cO (dT5 q z)
  have hf0 : f 0 = c (N.cO (q, z)) := congrArg c aW0
  have jw : ContMDiffAt (𝓡 3) (𝓡 3) ∞ phi 0 :=
    N.cnp q z (by simpa using hz)
  have lC : phi 0 ∈ c.source := by rw [aW0]; exact hsource
  have hf : ContDiffAt ℝ ∞ f 0 := contMDiffAt_iff_contDiffAt.mp
    (((contMDiffOn_extChartAt (I := 𝓡 3) (x := a) (n := ∞)).contMDiffAt
      (by simpa only [extChartAt_source] using
        (isOpen_extChartAt_source a).mem_nhds lC)).comp 0 jw)
  have hBk : ContDiffAt ℝ ∞ (bJp (G.embedding k) a s) (f 0) :=
    (hk0.2.2 s hs _ (hf0.symm ▸ hcenter)).1
  have iyj : ContDiffAt ℝ ∞ (bJq G.limit a s) (f 0) :=
    (hk0.2.2 s hs _ (hf0.symm ▸ hcenter)).2.1
  have hT : ContDiffAt ℝ ∞ T (f 0) := hBk.sub iyj
  have cnu (r : ℕ) (hr : r ≤ j) : ‖iteratedFDeriv ℝ r T (f 0)‖ ≤ eta := by
    change ‖iteratedFDeriv ℝ r (fun y =>
      bJp (G.embedding k) a s y -
        bJq G.limit a s y) (f 0)‖ ≤ eta
    rw [fun_iteratedFDeriv_sub_apply (hBk.of_le (by exact_mod_cast le_top))
      (iyj.of_le (by exact_mod_cast le_top)), hf0]
    exact ((hk ⟨r, by omega⟩).2.2 s hs _ hcenter).2.2.le
  let j' : Fin (m + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  let A := fun x => (T (f x)).bilinearComp (fderiv ℝ f x) (fderiv ℝ f x)
  have hA : ContDiffAt ℝ ∞ A 0 := hf.ewk hT
  have dEK : ‖iteratedFDeriv ℝ j A 0‖ ≤ B j' * eta :=
    hbound j' f T 0 hf hT (fun r hr => bfd q z hz hsource hcenter r (by omega))
      eta jh.le cnu
  let F0 : n6 → ℝ := fun y =>
    vh
        (avJ (G.embedding k) N.cO s)
        (chartAt E₂ q) y i l -
      vh
        (oP (G.limit.flow.metric s) N.cO)
        (chartAt E₂ q) y i l
  have heq : (fun x : E₃ => F0 (a4y x + (0, z)))
      =ᶠ[𝓝 (0 : E₃)] (fYI i l) ∘ A := by
    have iJ := jw.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source a).mem_nhds lC)
    have mJ : ∀ᶠ x : E₃ in 𝓝 0, x 2 + z ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
      have hc : ContinuousAt (fun x : E₃ => x 2 + z) 0 :=
        ((EuclideanSpace.proj 2 : E₃ →L[ℝ] ℝ).continuous.add continuous_const).continuousAt
      exact hc.preimage_mem_nhds (isOpen_Ioo.mem_nhds (by simpa using hz))
    filter_upwards [iJ, mJ] with x hx bSi
    exact xQ3 G k N q z a (hk0.1 hs) bSi hx i l
  have hscalar := (fYI i l).contDiff.contDiffAt.comp 0 hA
  have hFE := hscalar.congr_of_eventuallyEq heq
  have hE : ‖fYI i l‖ ≤ E0 :=
    Finset.single_le_sum (fun il _ => norm_nonneg (fYI il.1 il.2))
      (Finset.mem_univ (i, l))
  have cBT : ‖iteratedFDeriv ℝ j
      (fun x : E₃ => F0 (a4y x + (0, z))) 0‖ ≤
        E0 * B0 * eta := by
    rw [(heq.iteratedFDeriv ℝ j).self_of_nhds]
    calc
      _ ≤ ‖fYI i l‖ * ‖iteratedFDeriv ℝ j A 0‖ :=
        (fYI i l).norm_iteratedFDeriv_comp_left hA
          (by exact_mod_cast le_top)
      _ ≤ E0 * (B j' * eta) := mul_le_mul hE dEK (norm_nonneg _) hE0
      _ ≤ E0 * (B0 * eta) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun r _ => hB r) (Finset.mem_univ j')) jh.le) hE0
      _ = _ := by ring
  have hlin : ‖bTT‖ ^ j ≤ L0 ^ m :=
    (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) j).trans
      (pow_le_pow_right₀ hL0 hj)
  calc
    _ ≤ ‖iteratedFDeriv ℝ j
        (fun x : E₃ => F0 (a4y x + (0, z))) 0‖ *
          ‖bTT‖ ^ j :=
      fVf F0 z j
        (hFE.of_le (by exact_mod_cast le_top))
    _ ≤ (E0 * B0 * eta) * L0 ^ m :=
      mul_le_mul cBT hlin (pow_nonneg (norm_nonneg _) _) (by positivity)
    _ = A0 * eta := by dsimp only [A0]; ring
    _ < rho := cQ
end PoincareMT.je
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
local notation "Q0" => afz.trans ahg
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
theorem ab5v
    {ι κ : Type*} {e : ι → OpenPartialHomeomorph X0 V3}
    {d : κ → OpenPartialHomeomorph X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F0 : (ContinuousMap.id H0).HomotopyRel phi B0)
    (k : Bool)
    {R : Set X0} {c a b : ℝ} (ha : c < a) (hab : a < b) (hb : b < c + p)
    (hN : IsCompact (R ∩ aau phi ⁻¹' AddCircle.nV p a b))
    (he : j3 e (R ∩ aau phi ⁻¹' AddCircle.nV p a b))
    (cW : frontier (R ∩ aau phi ⁻¹' AddCircle.nV p a b) =
      ((R ∩ aau phi ⁻¹' AddCircle.nV p a b) ∩ frontier R) ∪
        ((R ∩ aau phi ⁻¹' {(a : C0)}) ∪
          (R ∩ aau phi ⁻¹' {(b : C0)})))
    {j : V2 → X0} (hj : e5 e j D)
    (hi : Topology.IsEmbedding (fun z : D => j z))
    (hjN : MapsTo j D (R ∩ aau phi ⁻¹' AddCircle.nV p a b))
    (kZ : ∀ z : D,
      j z ∈ frontier (R ∩ aau phi ⁻¹' AddCircle.nV p a b) ↔
        (z : V2) ∈ Q)
    (lW : ∀ z ∈ Q, j z ∈ R ∩ aau phi ⁻¹' {((if k then b else a : ℝ) : C0)})
    (kO : ∀ z : D, j z ∉ frontier R) :
    ∃ (P : uY e
        (R ∩ aau phi ⁻¹' AddCircle.nV p a b) j)
      (psi : C(H0, H0)) (A : Set X0) (G : C(unitInterval × X0, X0)),
      MapsTo P.map (D ×ˢ I) (frontier R)ᶜ ∧
      j3 e P.vY ∧ IsCompact P.vY ∧
      IsCompact A ∧ j3 e A ∧ P.wR ⊆ interior A ∧ A ⊆ interior R ∧
      (∀ x, G (0, x) = q5 phi x) ∧
      (∀ x, G (1, x) = q5 psi x) ∧
      (∀ (t : unitInterval) (x : X0), x ∉ interior A →
        G (t, x) = q5 phi x) ∧
      (∀ (t : unitInterval) (x : X0), (Q0 (G (t, x))).2 = rG phi x) ∧
      (∀ (t : unitInterval) (x : X0), (Q0 (G (t, x))).1.2 = wM phi x) ∧
      aa8 e d (acD (Fin 0) (Fin 3) L0 psi) ∧
      Nonempty (phi.HomotopyRel psi B0) ∧
      Nonempty ((ContinuousMap.id H0).HomotopyRel psi B0) ∧
      rG psi = rG phi ∧
      wM psi = wM phi ∧
      (R ∩ aau psi ⁻¹' {((if k then b else a : ℝ) : C0)}) =
        ((R ∩ aau phi ⁻¹' {((if k then b else a : ℝ) : C0)}) \ P.acw) ∪ P.agy ∧
      (R ∩ aau psi ⁻¹' {((if !k then b else a : ℝ) : C0)}) =
        (R ∩ aau phi ⁻¹' {((if !k then b else a : ℝ) : C0)}) ∧
      (R ∩ aau psi ⁻¹' AddCircle.nV p a b) = P.vY ∧
      IsOpen ((Subtype.val :
        ↥(R ∩ aau phi ⁻¹' AddCircle.nV p a b) → X0) ⁻¹' P.acw) ∧
      (∀ z ∈ D ×ˢ I,
        P.map z ∈ frontier (R ∩ aau phi ⁻¹' AddCircle.nV p a b) →
          P.map z ∈ R ∩ aau phi ⁻¹' {((if k then b else a : ℝ) : C0)}) := by
  cases k with
  | false =>
    exact ab5x hd jw F0 ha hab hb
      hN he cW hj hi hjN kZ lW kO
  | true =>
    exact ab5y hd jw F0 ha hab hb
      hN he cW hj hi hjN kZ lW kO
end PoincareMT.aY
end
