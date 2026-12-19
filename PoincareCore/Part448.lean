/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part447
local notation:max "Qa" => TopologicalSpace
local notation:max "Qb" => OpenPartialHomeomorph
local notation:max "Qc" => EuclideanSpace
local notation:max "Qd" => NormedAddCommGroup
local notation:max "Qe" => IsCompact
local notation:max "Qf" => MeasurableSpace
local notation:max "Qg" => ChartedSpace
local notation:max "Qh" => IsManifold
local notation:max "Qi" => ContMDiffOn
local notation:max "Qj" => NormedSpace
local notation:max "Qk" => BorelSpace
local notation:max "Qm" => Continuous
local notation:max "Qn" => DecidableEq
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory
open scoped Topology Manifold ContDiff
namespace PoincareMT.ah9
variable {n m : ℕ} {M : Type*} [Qa M]
  [Qg (Qc ℝ (Fin (n + 1))) M] [Qh (𝓡 (n + 1)) ∞ M]
  {e : M → Qc ℝ (Fin m)}
  {axK : Qc ℝ (Fin m) →L[ℝ] aW} {c0 c1 : ℝ → M}
  {H0 H1 : ℝ ≃o ℝ} {k degree : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => interior pJ
theorem uhj
    (A : ah9 (n := n + 1) e axK c0 c1 H0 H1 k degree)
    (he : ContMDiff (𝓡 (n + 1)) (𝓡 m) ∞ e) (hei : Topology.IsEmbedding e)
    (yA : q6.aKE (n := n + 1) e)
    (hA : ContMDiffOn (𝓡 2) (𝓡 (n + 1)) ∞ A.annulus.map S)
    (hc0 : Continuous (e ∘ c0)) (hc1 : Continuous (e ∘ c1))
    (hH0 : ∀ y, H0 (y + c9) = H0 y + degree)
    (hH1 : ∀ y, H1 (y + c9) = H1 y + degree)
    {x0 rho K beta : ℝ} (jD : 0 < rho)
    (aak : ContMDiff 𝓘(ℝ, ℝ) (𝓡 (n + 1)) 2 (fun t => c0 (t + A.arz x0)))
    (l7 : jV (n := n + 1) (fun t => c0 (t + A.arz x0)) 0 ≠ 0)
    (hsub : closedBall (g8 x0 0) (2 * rho) ⊆ bWu)
    (hK : 0 ≤ K) (aam : 0 < beta)
    (zQ : ∀ b ∈ closedBall (g8 x0 0) rho, ∀ r ∈ Ioc (0 : ℝ) rho,
      (∫ p in closedBall b r ∩ S, ∑ i : Fin 2, ‖A.annulus.column i p‖ ^ 2) ≤ K * r ^ beta)
    (g : RiemannianMetric (n + 1) M)
    (B : M → E →L[ℝ] E →L[ℝ] ℝ) (hB : Continuous B) {bound : ℝ} (hb : ∀ q, ‖B q‖ ≤ bound)
    (hsymm : ∀ q v w, B q v w = B q w v) (hpos : ∀ q v, 0 ≤ B q v v)
    {Cm : ℝ} (hCm : 0 ≤ Cm)
    (atg : ∀ (q : M) (v : E),
      v ∈ range (mfderiv (𝓡 (n + 1)) (𝓡 m) e q) → ‖v‖ ^ 2 ≤ Cm * B q v v)
    (hdiag : ∀ (q : M) (v : TangentSpace (𝓡 (n + 1)) q),
      B q (mfderiv (𝓡 (n + 1)) (𝓡 m) e q v)
        (mfderiv (𝓡 (n + 1)) (𝓡 m) e q v) = g.inner q v v)
    {modulus : ℝ} (hmod : 0 < modulus)
    (abP : ∀ p ∈ S, modulus * xZ g A.annulus.map p 0 0 =
      modulus⁻¹ * xZ g A.annulus.map p 1 1 ∧ xZ g A.annulus.map p 0 1 = 0)
    {C0 : ℝ} (hC0 : 0 ≤ C0)
    (hgrowth : let D := aIg (Real.sqrt modulus) (Real.sqrt_pos.mpr hmod).ne'
      let f := e ∘ (A.annulus.map ∘ D)
      ∀ p ∈ D ⁻¹' S, ‖∑ i : Fin 2, fderiv ℝ (fderiv ℝ f) p
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)‖ ≤
        C0 * ∑ i : Fin 2, ‖fderiv ℝ f p (EuclideanSpace.single i 1)‖ ^ 2) :
    let dQ := aOu (g8 x0 0)
      (Real.sqrt modulus) (Real.sqrt_pos.mpr hmod).ne'
    ∃ r : ℝ, 0 < r ∧ ∃ U : aW → M,
      ContMDiffOn (𝓡 2) (𝓡 (n + 1)) 1 U
        (closedBall (0 : aW) r ∩ {z | 0 ≤ z 1}) ∧
      EqOn U (A.annulus.map ∘ dQ) (ball (0 : aW) r ∩ {z | 0 < z 1}) ∧
      ∀ z ∈ closedBall (0 : aW) r, z 1 = 0 →
        U z = c0 (A.arz (x0 + Real.sqrt modulus * z 0)) := by
  let s := Real.sqrt modulus
  have hs : 0 < s := Real.sqrt_pos.mpr hmod
  let dQ := aOu (g8 x0 0) s hs.ne'
  let C := fun t => c0 (t + A.arz x0)
  let ell := fun z : aW => A.arz (x0 + s * z 0) - A.arz x0
  obtain ⟨tau, kB, H, Lambda, hH, aA9, U, az2, -, hV, hw, hUc, hUs, auN,
    htrace, aru, avF⟩ :=
    A.upH he hA hc0 hc1 hH0 hH1 jD hs hsub hK aam zQ
  have hell : ContinuousAt ell 0 :=
    (((A.cQq hH0 hH1).1.comp
      (continuous_const.add (continuous_const.mul (by fun_prop)))).sub
        continuous_const).continuousAt
  have ceA : ell 0 = 0 := by simp [ell]
  have boc := unK (e ∘ A.annulus.map)
    (g8 x0 0) s hs.ne' (by simpa only [Function.comp_assoc] using hgrowth)
  let O : Set aW := ball 0 (2 * tau) ∩ {z | 0 < z 1}
  have hO : IsOpen O := isOpen_ball.inter (isOpen_lt continuous_const (by fun_prop))
  have uqg (z : aW) (hz : z ∈ O) :
      ‖∑ i : Fin 2, fderiv ℝ (fderiv ℝ U) z
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)‖ ≤
        C0 * ∑ i : Fin 2, ‖fderiv ℝ U z (EuclideanSpace.single i 1)‖ ^ 2 := by
    have heq : U =ᶠ[𝓝 z] e ∘ (A.annulus.map ∘ dQ) := by
      filter_upwards [hO.mem_nhds hz] with p hp
      exact auN hp
    rw [heq.fderiv.fderiv_eq, heq.fderiv_eq]
    exact boc z (az2 hz)
  have aD2 (z : aW) (hz : z ∈ O) :
      xZ g (A.annulus.map ∘ dQ) z 0 0 =
          xZ g (A.annulus.map ∘ dQ) z 1 1 ∧
        xZ g (A.annulus.map ∘ dQ) z 0 1 = 0 :=
    unM g (g8 x0 0) hmod
      ((hA.contMDiffAt (isOpen_interior.mem_nhds (az2 hz))).mdifferentiableAt (by simp))
      (abP _ (az2 hz))
  obtain ⟨r, hr, -, -, F, hF, hFeq, k9l, -⟩ :=
    ueD g e he hei yA C aak l7
      B hB hb hsymm hpos hCm atg hdiag U _ (A.annulus.map ∘ dQ) ell kB
      hUc hV hw hUs auN hell ceA
      (fun z hz hz0 => by
        have h := htrace z (closedBall_subset_closedBall (by linarith : tau ≤ 2 * tau) hz) hz0
        simpa only [C, ell, sub_add_cancel] using h)
      aD2 hC0 hH (half_pos aam) aA9 uqg aru
      (by simpa only [show 2 * (beta / 2) = beta from by ring] using avF)
  refine ⟨r, hr, F, hF, hFeq, ?_⟩
  intro z hz hz0
  simpa only [C, ell, sub_add_cancel] using k9l z hz hz0
end PoincareMT.ah9
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology NNReal
namespace PoincareMT.agK
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Cover" => ℝ × ℝ
private theorem ukj
    {H : Plane → ℝ} {V W : Cover → ℝ} {F : Cover → Plane} {P : ℝ}
    (hHc : Qm H) (hWc : Qm W) (hFc : Qm F)
    (hWV : EqOn W V ajY) (e : Qb Cover Cover)
    (hsource : e.source = ajY)
    (he : (e : Cover → Cover) = a1C H V P)
    (hFeq : EqOn F (a2S e) e.target) :
    ∀ z ∈ closure ajY,
      F (H (afM z), W z / P) = afM z := by
  apply closure_minimal _ (isClosed_eq
    (hFc.comp ((hHc.comp bfx.continuous).prodMk (hWc.div_const P)))
    bfx.continuous)
  intro z hz
  change F (H (afM z), W z / P) = afM z
  have hzs : z ∈ e.source := hsource ▸ hz
  have bLH : (H (afM z), W z / P) = e z := by
    rw [he, hWV hz]
    rfl
  rw [bLH, hFeq (e.map_source hzs)]
  simp only [a2S, Function.comp_apply, e.left_inv hzs]
private theorem owT
    {H : Plane → ℝ} {V W : Cover → ℝ} {F : Cover → Plane} {P : ℝ}
    (hHc : Qm H) (hWc : Qm W) (hFc : Qm F)
    (hWV : EqOn W V ajY) (e : Qb Cover Cover)
    (hsource : e.source = ajY)
    (he : (e : Cover → Cover) = a1C H V P)
    (hFeq : EqOn F (a2S e) e.target)
    (hinner : ∀ x : Plane, ‖x‖ = 1 → H x = 0)
    (o9 : ∀ x : Plane, ‖x‖ = 2 → H x = 1)
    {r : ℝ} (hr : r = 1 ∨ r = 2) (phi : ℝ ≃ₜ ℝ)
    (jw : ∀ x : ℝ, phi x = (c9 / P) * W (r, x / c9)) (x : ℝ) :
    F (r - 1, x / c9) = afM (r, phi.symm x / c9) := by
  have hp : 0 < c9 := by unfold c9; positivity
  have hrad : r ∈ Icc (1 : ℝ) 2 := by rcases hr with rfl | rfl <;> norm_num
  have hz : (r, phi.symm x / c9) ∈ closure ajY := by
    rw [erb]
    exact hrad
  have hid := ukj hHc hWc hFc hWV e hsource he hFeq
    (r, phi.symm x / c9) hz
  have hH : H (afM (r, phi.symm x / c9)) = r - 1 := by
    rcases hr with rfl | rfl
    · rw [hinner]
      · norm_num
      · norm_num [afM, csN]
    · rw [o9]
      · norm_num
      · norm_num [afM, csN]
  have hangle : W (r, phi.symm x / c9) / P = x / c9 := by
    apply (eq_div_iff hp.ne').mpr
    calc
      _ = (c9 / P) * W (r, phi.symm x / c9) := by ring
      _ = phi (phi.symm x) := (jw (phi.symm x)).symm
      _ = x := phi.apply_symm_apply x
  simpa only [hH, hangle] using hid
variable {g : RiemannianMetric 2 Plane} (D : aO g)
theorem ukk
    {H : Plane → ℝ} {V : Cover → ℝ} (hHc : Qm H)
    (hHs : Qi (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (ab7 : ∀ x ∈ aaP, D.laplacian H x = 0)
    (hinner : ∀ x : Plane, ‖x‖ = 1 → H x = 0)
    (o9 : ∀ x : Plane, ‖x‖ = 2 → H x = 1)
    (hdV : ∀ z ∈ ajY, HasFDerivAt V (aVH D H z) z)
    {P : ℝ} (hP : 0 < P) (e : Qb Cover Cover)
    (hsource : e.source = ajY)
    (he : (e : Cover → Cover) = a1C H V P)
    (av3 : ∀ z ∈ e.source, e (z + (0, 1)) = e z + (0, 1))
    {F : Cover → Plane} (hFc : Qm F)
    (hFeq : EqOn F (a2S e) e.target) :
    ∃ aie ajd : aZI,
      ContDiff ℝ 1 aie.map ∧ ContDiff ℝ 1 ajd.map ∧
      StrictMono aie.map ∧ StrictMono ajd.map ∧
      (∀ x : ℝ, 0 < deriv aie.map x) ∧ (∀ x : ℝ, 0 < deriv ajd.map x) ∧
      (∀ x : ℝ, F (0, x / c9) = afM (1, aie.map x / c9)) ∧
      ∀ x : ℝ, F (1, x / c9) = afM (2, ajd.map x / c9) := by
  have ukl (z : Cover) (hz : z ∈ ajY) : V (z + (0, 1)) = V z + P := by
    have h := congrArg Prod.snd (av3 z (hsource ▸ hz))
    rw [he] at h
    change V (z + (0, 1)) / P = V z / P + 1 at h
    calc
      _ = (V (z + (0, 1)) / P) * P := (div_mul_cancel₀ _ hP.ne').symm
      _ = (V z / P + 1) * P := congrArg (fun a : ℝ => a * P) h
      _ = _ := by field_simp
  obtain ⟨J, K, W, hJc, bi1, hW, hWV, -, aM4⟩ :=
    ukm D hHc hHs ab7 hinner o9 hdV hP ukl
  obtain ⟨aSF, aie, aW0, bb1, -, hs0, -, k8j, -, -, hd0⟩ :=
    aM4 1 (Or.inl rfl)
  obtain ⟨bLI, ajd, b9Y, bCk, -, hs1, -, h7n, -, -, hd1⟩ :=
    aM4 2 (Or.inr rfl)
  refine ⟨aie, ajd, hs0, hs1, k8j, h7n, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [(hd0 x).deriv]
    exact inv_pos.mpr (div_pos (k8k D
      hHc hHs ab7 hinner o9 hJc bi1 (Or.inl rfl) _) hP)
  · intro x
    rw [(hd1 x).deriv]
    exact inv_pos.mpr (div_pos (k8k D
      hHc hHs ab7 hinner o9 hJc bi1 (Or.inr rfl) _) hP)
  · intro x
    rw [bb1]
    simpa only [sub_self] using owT hHc hW.continuous hFc hWV
      e hsource he hFeq hinner o9 (Or.inl rfl) aSF aW0 x
  · intro x
    rw [bCk]
    convert! owT hHc hW.continuous hFc hWV
      e hsource he hFeq hinner o9 (Or.inr rfl) bLI b9Y x using 1
    norm_num
end PoincareMT.agK
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology
namespace PoincareMT
theorem leJ
    {I : Type*} [Finite I] (S lower : I → Set d6)
    (hclosed : ∀ i, IsClosed (S i))
    {gamma : ℝ → d6} {T : ℝ} {K U : Set d6}
    (hU : IsOpen U) (cW : frontier U = gamma '' Icc 0 T ∪ K)
    (kO : Disjoint (gamma '' Ioo 0 T) K)
    (jG : ∀ i, lower i ⊆ gamma '' Ioo 0 T)
    (wD : ∀ i, S i \ lower i ⊆ U) :
    IsOpen (⋃ i, S i)ᶜ ∧ K ⊆ (⋃ i, S i)ᶜ := by
  refine ⟨(isClosed_iUnion_of_finite hclosed).isOpen_compl, ?_⟩
  intro p hpK hpS
  obtain ⟨i, hpi⟩ := mem_iUnion.mp hpS
  by_cases hp : p ∈ lower i
  · exact disjoint_left.mp kO (jG i hp) hpK
  · have hpU := wD i ⟨hpi, hp⟩
    have ah0 : p ∈ frontier U := cW ▸ Or.inr hpK
    exact (disjoint_frontier_iff_isOpen.mpr hU).le_bot ⟨ah0, hpU⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology ContDiff Manifold
open PoincareMT.Topology.Surface
namespace PoincareMT
variable {F : Qb d6 d6}
  {lo : ℝ → ℝ} {a b ua wa ub wb ra rb : ℝ}
  (B : ajc F lo a b ua wa ub wb ra rb)
theorem lgZ
    (right : Bool) (p : Fin B.interface.count × Bool)
    (hp : p ≠ if right then (B.agp, false) else (B.agr, true)) :
    ((B.ajE right).map '' Icc (0 : ℝ) 1) ∩ (B.face p).carrier ⊆
      {(B.ajE right).map (if right then 1 else 0)} := by
  rintro z ⟨⟨t, ht, rfl⟩, hz⟩
  have u7 := (B.pair p.1).c8D hz
  rw [B.fGq right ht] at u7
  rcases p with ⟨i, s⟩
  cases right
  · have hi : i = B.agr := by
      apply Fin.ext
      have hc : B.cut i.castSucc = B.cut 0 := by
        rw [B.aJ7]
        exact le_antisymm u7.1.1 (by
          simpa only [B.aJ7] using B.aof.monotone (Fin.zero_le i.castSucc))
      have hv := congrArg Fin.val (B.aof.injective hc)
      exact hv
    subst i
    cases s
    · have he := (B.pair B.agr).fGr hz (by
        rw [B.fGq false ht]
        exact B.aJ7.symm)
      change (B.ajE false).map t = B.coordinates
        (m8.symm (B.cut 0, 0)) at he
      rw [B.aJ7] at he
      change (B.ajE false).map t = (B.ajE false).map 0
      rw [B.bSf false 0]
      change (B.ajE false).map t = B.coordinates
        (m8.symm (0, 0 * B.height 0))
      simpa only [zero_mul] using he
    · exact False.elim (hp rfl)
  · have hi : i = B.agp := by
      apply Fin.ext
      have hc : B.cut i.succ = B.cut (Fin.last B.interface.count) := by
        rw [B.aId]
        exact le_antisymm (by
          simpa only [B.aId] using B.aof.monotone (Fin.le_last i.succ)) u7.1.2
      have hv := congrArg Fin.val (B.aof.injective hc)
      simp only [Fin.val_succ, Fin.val_last] at hv
      change i.val = B.interface.count - 1
      omega
    subst i
    cases s
    · exact False.elim (hp rfl)
    · have hlast : B.agp.succ = Fin.last B.interface.count := by
        apply Fin.ext
        have hn := B.interface.count_pos
        simp only [ajc.agp, Fin.val_succ, Fin.val_last]
        omega
      have he := (B.pair B.agp).fbN hz (by
        rw [B.fGq true ht]
        exact (congrArg B.cut hlast |>.trans B.aId).symm)
      change (B.ajE true).map t = B.coordinates (m8.symm
        (B.cut B.agp.succ, B.aur B.agp (B.cut B.agp.succ))) at he
      rw [(B.a1s B.agp).2, hlast, B.aId,
        B.interface.cGM, ← B.crF] at he
      change (B.ajE true).map t = (B.ajE true).map 1
      rw [B.bSf true 1]
      change (B.ajE true).map t = B.coordinates
        (m8.symm (1, 1 * B.height 1))
      simpa only [one_mul] using he
theorem oIx (right : Bool) :
    (B.ajE right).map '' Icc (0 : ℝ) 1 ⊆
      (B.face (if right then (B.agp, false) else (B.agr, true))).carrier := by
  cases right
  · exact ((B.pair B.agr).upper.aPE 2).trans
      (B.pair B.agr).upper.aoL.frontier_subset
  · exact ((B.pair B.agp).lower.aPE 0).trans
      (B.pair B.agp).lower.aoL.frontier_subset
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology
namespace PoincareMT.bWG
theorem eJh {gamma : ℝ → d6} {a b : ℝ}
    {U : Set d6} (C : bWG gamma a b U)
    (i : Fin C.count) (right : Bool) :
    ((C.rE i).ajE right).map 0 =
      gamma (C.cut (if right then i.succ else i.castSucc)) := by
  have hstep : C.cut i.castSucc ≤ C.cut i.succ :=
    (C.aof (Fin.castSucc_lt_succ (i := i))).le
  have jG : gamma (C.cut (if right then i.succ else i.castSucc)) ∈
      (C.rE i).akz := by
    rw [C.dAN]
    refine ⟨C.cut (if right then i.succ else i.castSucc), ?_, rfl⟩
    cases right
    · exact ⟨le_rfl, hstep⟩
    · exact ⟨hstep, le_rfl⟩
  have j8 : gamma (C.cut (if right then i.succ else i.castSucc)) ∈
      (if right then (C.rE i).ajW else (C.rE i).akV) := by
    cases right
    · change gamma (C.cut i.castSucc) ∈ (C.rE i).akV
      rw [C.eNL]
      exact left_mem_segment ℝ _ _
    · change gamma (C.cut i.succ) ∈ (C.rE i).ajW
      rw [C.eNM]
      exact left_mem_segment ℝ _ _
  rw [← (C.rE i).aVu right] at j8
  obtain ⟨t, ht, he⟩ := j8
  have ht0 := (eNB (C.rE i) right ht).mp
    (he.symm ▸ jG)
  simpa only [ht0] using he
end PoincareMT.bWG
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped ENNReal Topology
namespace PoincareMT
theorem uQg
    {R a : ℝ} (hR : 0 < R) (ha : a ∈ Ioo (0 : ℝ) Real.pi) :
    polarCoord.symm '' (Ioo (0 : ℝ) R ×ˢ Ioo 0 a) =
      {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < R ^ 2 ∧ 0 < p.2 ∧
        0 < Real.sin a * p.1 - Real.cos a * p.2} := by
  ext p
  constructor
  · rintro ⟨⟨r, t⟩, ⟨hr, ht⟩, rfl⟩
    change (r * Real.cos t) ^ 2 + (r * Real.sin t) ^ 2 < R ^ 2 ∧
      0 < r * Real.sin t ∧
      0 < Real.sin a * (r * Real.cos t) - Real.cos a * (r * Real.sin t)
    have hnorm : (r * Real.cos t) ^ 2 + (r * Real.sin t) ^ 2 = r ^ 2 := by
      calc
        _ = r ^ 2 * (Real.cos t ^ 2 + Real.sin t ^ 2) := by ring
        _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    refine ⟨by rw [hnorm]; nlinarith [hr.1, hr.2],
      mul_pos hr.1 (Real.sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans ha.2)), ?_⟩
    have hdet : Real.sin a * (r * Real.cos t) - Real.cos a * (r * Real.sin t) =
        r * Real.sin (a - t) := by rw [Real.sin_sub]; ring
    rw [hdet]
    exact mul_pos hr.1 (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr ht.2)
      (by linarith [ht.1, ha.2]))
  · rcases p with ⟨x, y⟩
    rintro ⟨hnorm, hy, hdet⟩
    have hsource : (x, y) ∈ polarCoord.source := Or.inr hy.ne'
    let P := polarCoord (x, y)
    have hP : 0 < P.1 ∧ -Real.pi < P.2 ∧ P.2 < Real.pi := polarCoord.map_source hsource
    have hxy : (P.1 * Real.cos P.2, P.1 * Real.sin P.2) = (x, y) :=
      polarCoord.left_inv hsource
    have hx : x = P.1 * Real.cos P.2 := (congrArg Prod.fst hxy).symm
    have hy' : y = P.1 * Real.sin P.2 := (congrArg Prod.snd hxy).symm
    have hsin : 0 < Real.sin P.2 := (mul_pos_iff_of_pos_left hP.1).mp (hy' ▸ hy)
    have ht : 0 < P.2 := by
      by_contra h
      have atw := Real.sin_nonpos_of_nonpos_of_neg_pi_le (le_of_not_gt h) hP.2.1.le
      linarith
    have hdet' : Real.sin a * x - Real.cos a * y = P.1 * Real.sin (a - P.2) := by
      rw [hx, hy', Real.sin_sub]
      ring
    have h8f : 0 < Real.sin (a - P.2) :=
      (mul_pos_iff_of_pos_left hP.1).mp (hdet' ▸ hdet)
    have hta : P.2 < a := by
      by_contra h
      have atw := Real.sin_nonpos_of_nonpos_of_neg_pi_le
        (sub_nonpos.mpr (le_of_not_gt h)) (by linarith [ha.1, hP.2.2])
      linarith
    have a3U : x ^ 2 + y ^ 2 = P.1 ^ 2 := by
      rw [hx, hy']
      calc
        _ = P.1 ^ 2 * (Real.cos P.2 ^ 2 + Real.sin P.2 ^ 2) := by ring
        _ = P.1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    refine ⟨P, ⟨⟨hP.1, ?_⟩, ht, hta⟩, hxy⟩
    rw [a3U] at hnorm
    nlinarith
theorem uQh
    {R a : ℝ} (hR : 0 < R) (ha : a ∈ Ioo (0 : ℝ) Real.pi) :
    volume {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < R ^ 2 ∧ 0 < p.2 ∧
      0 < Real.sin a * p.1 - Real.cos a * p.2} =
        ENNReal.ofReal (R ^ 2 / 2) * ENNReal.ofReal a := by
  rw [← uQg hR ha]
  simpa only [sub_zero] using
    uFX hR (neg_nonpos.mpr Real.pi_pos.le) ha.2.le
theorem uQi
    {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) Real.pi) (p : ℝ × ℝ) :
    (0 < p.2 ∧ 0 < Real.sin a * p.1 - Real.cos a * p.2) ↔
      ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ p = (s + t * Real.cos a, t * Real.sin a) := by
  have hsin := Real.sin_pos_of_pos_of_lt_pi ha.1 ha.2
  constructor
  · rintro ⟨hp, hdet⟩
    refine ⟨(Real.sin a * p.1 - Real.cos a * p.2) / Real.sin a,
      p.2 / Real.sin a, div_pos hdet hsin, div_pos hp hsin, ?_⟩
    apply Prod.ext
    · dsimp
      field_simp
      ring
    · dsimp
      exact (div_mul_cancel₀ p.2 hsin.ne').symm
  · rintro ⟨s, t, hs, ht, rfl⟩
    change 0 < t * Real.sin a ∧
      0 < Real.sin a * (s + t * Real.cos a) - Real.cos a * (t * Real.sin a)
    refine ⟨mul_pos ht hsin, ?_⟩
    have heq : Real.sin a * (s + t * Real.cos a) - Real.cos a * (t * Real.sin a) =
        Real.sin a * s := by ring
    rw [heq]
    exact mul_pos hsin hs
theorem uPw
    {R a : ℝ} (hR : 0 < R) (ha : a ∈ Ioo (0 : ℝ) Real.pi) :
    volume {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < R ^ 2 ∧
      ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ p = (s + t * Real.cos a, t * Real.sin a)} =
        ENNReal.ofReal (R ^ 2 / 2) * ENNReal.ofReal a := by
  have heq : {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < R ^ 2 ∧
      ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ p = (s + t * Real.cos a, t * Real.sin a)} =
      {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < R ^ 2 ∧ 0 < p.2 ∧
        0 < Real.sin a * p.1 - Real.cos a * p.2} := by
    ext p
    exact and_congr_right (fun _ => (uQi ha p).symm)
  rw [heq]
  exact uQh hR ha
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology ContDiff Manifold
open PoincareMT.Topology.Surface Poincare.Topology.Plane.anf
open aeO
namespace PoincareMT
theorem oG4
    {I : Type*} [Finite I]
    (H : Qb (ℝ × ℝ) d6) (r : ℝ)
    (face : Bool × Bool → auq d6) (positive : Bool)
    (C : Bool × Bool → Qb d6 d6)
    (b : Bool × Bool → AffineBasis (Fin 3) ℝ d6)
    (hC : ∀ i, Qi (𝓡 2) (𝓡 2) ∞ (C i) (C i).source)
    (hCi : ∀ i, Qi (𝓡 2) (𝓡 2) ∞ (C i).symm (C i).target)
    (hsource : ∀ i, convexHull ℝ (range (b i)) ⊆ (C i).source)
    (o7 : ∀ i, (face i).carrier = C i '' convexHull ℝ (range (b i)))
    (fq : ∀ i k, ((face i).boundary k).map = C i ∘
      adz (b i (k.succAbove 0)) (b i (k.succAbove 1)))
    (hsub : ∀ i, (face i).carrier ⊆ H '' (H.source ∩
      (aey 0 i) '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2}))
    (kJ : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ((face i).boundary 1).map t =
      H (aey 0 i (0, t * r)))
    (fO : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ((face i).boundary 2).map t =
      H (aey 0 i (t * r, 0)))
    (ahd : ∀ i t, ((face i).boundary 0).map t =
      (1 - t) • H (aey 0 i (r, 0)) +
        t • H (aey 0 i (0, r)))
    (L : I → d6 ≃L[ℝ] d6)
    (lo : I → ℝ → ℝ) (a d ua wa ub wb ra rb : I → ℝ)
    (B : ∀ i, ajc (L i).toHomeomorph.toOpenPartialHomeomorph
      (lo i) (a i) (d i) (ua i) (wa i) (ub i) (wb i) (ra i) (rb i))
    {U K R : Set d6}
    (aQm : (fun t : ℝ => H (0, t * r)) '' Icc 0 1 ∪
      (fun t : ℝ => H (t * r, 0)) '' Icc 0 1 ⊆ K)
    (ffr : (⋃ i, ⋃ (_ : if positive then i = (true, true) else i ≠ (true, true)),
      (face i).carrier) ⊆ R)
    (fL2 : ∀ i, (B i).carrier ⊆ R)
    (jG : ∀ i, (B i).akz ⊆ K)
    (hcover : ∀ p ∈ closure U ∩ K, ∃ W : Set d6,
      IsOpen W ∧ p ∈ W ∧ W ∩ closure U ⊆ R)
    (T : vE) (hT : T.tobzA.support = closure (U \ R)) :
    ∃ S : vE,
      S.tobzA.support = T.tobzA.support ∧
      S.tobzA.caI T.tobzA ∧
      (∀ i, (if positive then i = (true, true) else i ≠ (true, true)) →
        ∀ t : S.Triangle, aqX
          (OpenPartialHomeomorph.refl d6) (C i) (acE S t) (b i)) ∧
      (∀ i (t : S.Triangle) (j : Fin (B i).interface.count × Bool),
        aqX (OpenPartialHomeomorph.refl d6)
            ((B i).adI j) (acE S t) ((B i).aa5 j)) := by
  classical
  let _ := Fintype.ofFinite I
  choose cuts _ kS using fun i => oHq
    (L i) (B i) (fL2 i) (jG i) hcover
  let gv9 := (Finset.univ : Finset I).toList.flatMap cuts
  have hmem (i : I) {l : Plane →ᵃ[ℝ] ℝ} (hl : l ∈ cuts i) : l ∈ gv9 :=
    List.mem_flatMap.mpr ⟨i, by simp, hl⟩
  let T₁ := T.ac7 gv9
  have hT₁ : T₁.tobzA.support = closure (U \ R) :=
    (T.bxH gv9).trans hT
  obtain ⟨iaS, _, hsupport, adJ⟩ := lf5
    H r face positive C b hC hCi hsource o7 fq hsub kJ fO ahd
    aQm ffr hcover T₁ hT₁
  refine ⟨T₁.ac7 iaS,
    hsupport.trans (T.bxH gv9),
    (T₁.dQy iaS).trans (T.dQy gv9), adJ, ?_⟩
  intro i
  apply kS i
  · rw [hsupport, hT₁]
  · intro l hl
    apply T₁.oHr iaS l
    exact T.dNG gv9 (hmem i hl)
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open Poincare.Topology.Plane.Curves PoincareMT.Topology.Surface
open aeO
namespace PoincareMT
theorem uQm
    {gamma : ℝ → d6} (hg : ContDiff ℝ ∞ gamma) {T r b delta : ℝ}
    (hr : 0 < r) (hrT : r < T) (hb : b ∈ Ioo (0 : ℝ) T) (hdelta : 0 < delta)
    (terminal : Bool) (o8 : (if terminal then b else r) < if terminal then T - r else b)
    (hinj : InjOn gamma (Icc 0 T))
    (l7 : ∀ t ∈ Ioo (0 : ℝ) T, deriv gamma t ≠ 0)
    {K U V Z O : Set d6} (hK : IsCompact K)
    (cQK : ∀ t ∈ Ioo (0 : ℝ) T, gamma t ∉ K)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (cW : frontier U = gamma '' Icc 0 T ∪ K) (hfV : frontier V = frontier U)
    (acX : ∀ t ∈ Ioo (0 : ℝ) T, ∀ᶠ z in 𝓝[>] (0 : ℝ),
      gamma t + z • ajJ (deriv gamma t) ∈ U)
    (H : OpenPartialHomeomorph (ℝ × ℝ) d6)
    (F : Bool × Bool → OpenPartialHomeomorph (ℝ × ℝ) d6)
    (positive vertical : Bool)
    (hsource : ∀ i,
      {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r} ⊆ (F i).source)
    (hF : ∀ i, ContDiffOn ℝ ∞ (F i) (F i).source)
    (hFi : ∀ i, ContDiffOn ℝ ∞ (F i).symm (F i).target)
    (fO : ∀ i, ∀ s ∈ Icc (0 : ℝ) r,
      F i (s, 0) = H (aey 0 i (s, 0)))
    (kJ : ∀ i, ∀ s ∈ Icc (0 : ℝ) r,
      F i (0, s) = H (aey 0 i (0, s)))
    (ahd : ∀ i, ∀ t : ℝ, F i ((1 - t) * r, t * r) =
      (1 - t) • F i (r, 0) + t • F i (0, r))
    (aus : ∀ i,
      F i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r} ⊆
        H '' (H.source ∩ (aey 0 i) ''
          {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2}))
    (mJ : ∀ s : ℝ, H (if vertical then (0, s) else (s, 0)) =
      gamma (if terminal then T - s else s))
    (htip : (if vertical then ((0 : ℝ), r) else (r, 0)) ∈ H.source)
    (L : (ℝ × ℝ) ≃L[ℝ] d6)
    {f : ℝ → ℝ} {a0 a1 ua wa ub wb ra rb : ℝ} (ha01 : a0 < a1)
    (B : ajc
      (m8.trans L).toHomeomorph.toOpenPartialHomeomorph
      f a0 a1 ua wa ub wb ra rb)
    (hbase : L (if terminal then a1 else a0, f (if terminal then a1 else a0)) = gamma b)
    (azZ : ∃ speed : ℝ, 0 < speed ∧
      deriv gamma b = speed • L (1, deriv f (if terminal then a1 else a0)))
    (adx : 0 < inner ℝ (ajJ (deriv gamma b))
      (if terminal then L (ub, wb) else L (ua, wa)))
    (jG : B.akz = if terminal then gamma '' Icc 0 b else gamma '' Icc b T)
    (hBopen : B.carrier \ B.akz ⊆ U)
    (hZ : IsClosed Z) (cAi : Z ∩ frontier U ⊆ K)
    (hO : IsOpen O)
    (d6Z : gamma '' Icc (if terminal then b else r) (if terminal then T - r else b) ⊆ O) :
    let selected := if vertical then (positive, true) else (true, positive)
    let vC := if vertical then F selected (r, 0) - F selected (0, r)
      else F selected (0, r) - F selected (r, 0)
    let rho := if terminal then rb else ra
    let w := if terminal then L (ub, wb) else L (ua, wa)
    let C := ⋃ i, ⋃ (_ : if positive then i = (true, true) else i ≠ (true, true)),
      F i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r}
    let P := B.carrier ∪ Z
    C ⊆ closure U → Disjoint C P →
    C ∩ frontier U ⊆ (fun s => gamma (if terminal then T - s else s)) '' Icc 0 r ∪ K →
    (∃ W : Set d6, IsOpen W ∧
      gamma (if terminal then T else 0) ∈ W ∧ W ∩ closure U ⊆ C) →
    ∃ E : bWG gamma
        (if terminal then b else r) (if terminal then T - r else b) U,
      E.length ≤ 1 ∧ E.length * rho < delta ∧
      E.direction (if terminal then T - r else r) = vC ∧ E.direction b = rho • w ∧
      (∀ z ∈ Icc (0 : ℝ) 1, gamma (if terminal then T - r else r) +
        z • E.direction (if terminal then T - r else r) ∈ C) ∧
      (∀ z ∈ Icc (0 : ℝ) 1, gamma b + z • E.direction b ∈ P) ∧
      (∀ i, (E.rE i).carrier ⊆ O) ∧
      (∀ i, (C ∪ P) ∩ (E.rE i).carrier =
        (if E.cut i.castSucc = (if terminal then b else r) then (E.rE i).akV else ∅) ∪
          (if E.cut i.succ = (if terminal then T - r else b) then (E.rE i).ajW else ∅)) ∧
      ∀ p ∈ (if terminal then Ioc b T else Ico 0 b),
        ∃ W : Set d6, IsOpen W ∧ gamma p ∈ W ∧
          W ∩ closure U ⊆ C ∪ ⋃ i, (E.rE i).carrier := by
  intro selected vC rho w C P aBf hCP bao aij
  obtain ⟨d, hdC, hdP, eN9, gwe, n, c, R, G, g,
      hn, hmono, uQO, uQP, epsilon, hepsilon, he1, aQl⟩ :=
    uO6 hg hr hrT hb terminal o8 hinj l7
      hK cQK hU hV hUV cW hfV acX H F positive vertical hsource hF hFi
      fO kJ ahd aus mJ htip L ha01 B hbase azZ adx
      jG hBopen hZ cAi hO d6Z aBf hCP bao aij
  have jD : 0 < rho := by
    cases terminal
    · exact B.dNY
    · exact B.erL
  let ell := min epsilon (delta / rho) / 2
  have hmin : 0 < min epsilon (delta / rho) := lt_min hepsilon (div_pos hdelta jD)
  have hell : 0 < ell := half_pos hmin
  have jyy : ell < epsilon := (half_lt_self hmin).trans_le (min_le_left _ _)
  have uQQ : ell * rho < delta :=
    (lt_div_iff₀ jD).mp ((half_lt_self hmin).trans_le (min_le_right _ _))
  obtain ⟨bands, h9K, apj, hsep, hadj, kS, hcover⟩ :=
    aQl (fun _ => ell) (fun _ => ⟨hell, jyy⟩)
  let E : bWG gamma
      (if terminal then b else r) (if terminal then T - r else b) U :=
    { count := n
      count_pos := hn
      cut := c
      aof := hmono
      gvE := uQO
      gvF := uQP
      direction := d
      frame := R
      parameter := G
      graph := g
      length := ell
      length_pos := hell
      rE := bands
      dAN := fun i => (apj i).1
      eNL := fun i => (apj i).2.1
      eNM := fun i => (apj i).2.2.1
      occupied := fun i => (apj i).2.2.2.1
      cQP := fun i => (apj i).2.2.2.2
      separated := hsep
      adjacent := hadj }
  exact ⟨E, jyy.le.trans he1, uQQ, hdC, hdP, eN9, gwe,
    h9K, kS, hcover⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology ContDiff
open PoincareMT.Topology.Surface aeO
namespace PoincareMT
theorem uGI
    {sigma : ℝ → d6} (hs : ContDiff ℝ ∞ sigma) {T : ℝ}
    (hinj : InjOn sigma (Icc 0 T))
    (l7 : ∀ t ∈ Ioo (0 : ℝ) T, deriv sigma t ≠ 0)
    {K U V Z : Set d6} (hK : IsCompact K)
    (kO : ∀ t ∈ Ioo (0 : ℝ) T, sigma t ∉ K)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (cW : frontier U = sigma '' Icc 0 T ∪ K) (hfV : frontier V = frontier U)
    (hZ : IsClosed Z) (ldI : Disjoint (sigma '' Icc 0 T) Z)
    (r : Bool → ℝ) (hr : ∀ e, 0 < r e) (aSD : ∀ e, r e ≤ T / 3)
    (H : Bool → OpenPartialHomeomorph (ℝ × ℝ) d6)
    (F : Bool → Bool × Bool → OpenPartialHomeomorph (ℝ × ℝ) d6)
    (positive : Bool → Bool)
    (hcap : ∀ e i,
      {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r e} ⊆ (F e i).source ∧
      ContDiffOn ℝ ∞ (F e i) (F e i).source ∧
      ContDiffOn ℝ ∞ (F e i).symm (F e i).target ∧
      (∀ s ∈ Icc (0 : ℝ) (r e), F e i (s, 0) = H e (aey 0 i (s, 0))) ∧
      (∀ s ∈ Icc (0 : ℝ) (r e), F e i (0, s) = H e (aey 0 i (0, s))) ∧
      (∀ t : ℝ, F e i ((1 - t) * r e, t * r e) =
        (1 - t) • F e i (r e, 0) + t • F e i (0, r e)) ∧
      F e i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r e} ⊆
        H e '' ((H e).source ∩ (aey 0 i) ''
          {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2}))
    (mJ : ∀ (e : Bool) (s : ℝ), H e (0, s) = sigma (if e then T - s else s))
    (htip : ∀ e, ((0 : ℝ), r e) ∈ (H e).source) :
    let C (e : Bool) := ⋃ i,
      ⋃ (_ : if positive e then i = (true, true) else i ≠ (true, true)),
        F e i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r e}
    (∀ e, C e ⊆ closure U) → Disjoint (C false) (C true) →
    (∀ e : Bool, C e ∩ frontier U ⊆
      (fun s => sigma (if e then T - s else s)) '' Icc 0 (r e) ∪ K) →
    (∀ e : Bool, ∃ W : Set d6, IsOpen W ∧
      sigma (if e then T else 0) ∈ W ∧ W ∩ closure U ⊆ C e) →
    ∃ reversed : Bool,
      let g : ℝ → d6 := fun t => sigma (if reversed then T - t else t)
      let r' (e : Bool) := r (if reversed then !e else e)
      ∃ E : bWG g (r' false) (T - r' true) U,
        (∀ i, Disjoint (E.rE i).carrier Z) ∧
        (∀ i, (C false ∪ C true) ∩ (E.rE i).carrier =
          (if E.cut i.castSucc = r' false then (E.rE i).akV else ∅) ∪
            (if E.cut i.succ = T - r' true then (E.rE i).ajW else ∅)) ∧
        ∀ p ∈ Icc (0 : ℝ) T, ∃ W : Set d6, IsOpen W ∧ sigma p ∈ W ∧
          W ∩ closure U ⊆ (C false ∪ C true) ∪ ⋃ i, (E.rE i).carrier := by
  intro C aBf hCC bao aij
  obtain ⟨reversed, d, n, c, L, G, f, ell, hn, hmono, fO, hlast, hell,
      bands, h9K, apj, hsep, hadj, kS, hcover⟩ :=
    jxl hs hinj l7 hK kO
      hU hV hUV cW hfV r hr aSD H F positive (fun _ => true)
      (fun e i => (hcap e i).1) (fun e i => (hcap e i).2.1)
      (fun e i => (hcap e i).2.2.1) (fun e i => (hcap e i).2.2.2.1)
      (fun e i => (hcap e i).2.2.2.2.1) (fun e i => (hcap e i).2.2.2.2.2.1)
      (fun e i => (hcap e i).2.2.2.2.2.2) mJ htip hZ.isOpen_compl
      (fun _ hp => disjoint_left.mp ldI hp) aBf hCC bao aij
  let g : ℝ → d6 := fun t => sigma (if reversed then T - t else t)
  let r' (e : Bool) := r (if reversed then !e else e)
  let E : bWG g (r' false) (T - r' true) U :=
    { count := n
      count_pos := hn
      cut := c
      aof := hmono
      gvE := fO
      gvF := hlast
      direction := d
      frame := L
      parameter := G
      graph := f
      length := ell
      length_pos := hell
      rE := bands
      dAN := fun i => (apj i).1
      eNL := fun i => (apj i).2.1
      eNM := fun i => (apj i).2.2.1
      occupied := fun i => (apj i).2.2.2.1
      cQP := fun i => (apj i).2.2.2.2
      separated := hsep
      adjacent := hadj }
  refine ⟨reversed, E, fun i => disjoint_left.mpr (fun _ hp => h9K i hp), kS, ?_⟩
  intro p hp
  have u7 : (if reversed then T - p else p) ∈ Icc (0 : ℝ) T := by
    cases reversed
    · exact hp
    · change T - p ∈ Icc (0 : ℝ) T
      constructor <;> linarith [hp.1, hp.2]
  obtain ⟨W, hW, hpW, hcov⟩ := hcover _ u7
  refine ⟨W, hW, ?_, hcov⟩
  cases reversed
  · exact hpW
  · simpa only [if_true, sub_sub_cancel] using hpW
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem t9h
    (ag7 : aVC.{u}) (aoN : aLi.{u})
    {M : Type u} [Qa M] [T2Space M] [SecondCountableTopology M]
    [Qg lQ M] [Qh (𝓡 3) ∞ M]
    {a b : ℝ} {F : bY 3 M (Icc a b)}
    {Gamma : ContinuousMap abk (yW (M := M))} {zeta : ℝ}
    (compact : Qe (univ : Set M)) (V : cln F)
    (C : bmm V.flow.geometry Gamma zeta)
    (E : dPD V.flow.geometry C)
    (hab : a < b) {eta : ℝ} (jh : 0 < eta) :
    ∃ T : ℝ, a ≤ T ∧ T < b ∧
      Real.exp (V.flow.geometry.K2 * (b - T)) < 4 / 3 ∧
      ∀ z : abk, ∃ cutoff : ℝ, 0 < cutoff ∧
        ∀ circumference (h : 0 < circumference), circumference < 1 → circumference < cutoff →
          als (F.metric b)
              ((C.solutions circumference h).projected ⟨b, hab.le, le_rfl⟩ z) ≤
            aVD F (als (F.metric a) (C.approximation.family z)) b +
              eta / 2 ∨
            ∀ t ∈ Icc T b, aik (V.flow.geometry.product circumference h).flow
              ((C.solutions circumference h).curve z) t < eta / 2 := by
  let : CompactSpace M := ⟨compact⟩
  exact t9B ag7 aoN compact V C E
    (t8I F V) hab jh
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
theorem wWt (n : ℕ)
    (P : b2k.{u} n) :
    Nonempty (gFi.{u} n) := by
  classical
  refine ⟨{
    data := iB2 P.cnb_generalized
    yyA := ?_
    gF1 := ?_
    iq7 := ?_ }⟩
  · intro M _ _ _ _ _ _ _ _ _ K
    by_cases aeV : aWx K
    · exact Or.inl aeV
    · exact Or.inr (P.gF1 K aeV)
  · intro M _ _ _ _ _ _ _ _ _ K hK
    exact P.gF1 K hK
  · intro M _ _ _ _ _ _ _ _ _ K
    exact P.iq7 K
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.aFB.Positive.a9e
variable {M : Type u} [Qa M]
  [Qg (Qc ℝ (Fin 3)) M]
  [Qh (𝓡 3) ∞ M] [Qf M] [Qk M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [ConnectedSpace M]
  {K : oz 3 M}
  {S : RiemannianMetric.aHG (K.flow.metric 0)} {epsilon D R : ℝ}
  (G : a9e K S epsilon D R)
  (N : d9 (K.flow.metric 0))
theorem v77
    (oQ : N.epsilon = epsilon) (jg : N.scale = G.b9.adU.scale)
    {a b : ℝ} {x y : M} (hx : x ∈ N.region a b) (hy : y ∈ N.region a b) :
    adk (K.flow.metric 0) (N.region a b) x y <
      ENNReal.ofReal (R * a5L K S.center ^ (-1 / 2 : ℝ)) := by
  have hepsilon : 0 < epsilon := oQ ▸ N.epsilon_pos
  have hroot : Real.sqrt (1 + N.epsilon) ≤ 2 := by
    have hsq := Real.sq_sqrt (show 0 ≤ 1 + N.epsilon by linarith [N.epsilon_pos])
    nlinarith [Real.sqrt_nonneg (1 + N.epsilon), N.aiJ]
  have lCX : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have mJ : |(N.dD y).2 - (N.dD x).2| ≤
      2 * epsilon⁻¹ := by
    have hx' := (N.aa3 x hx.1).2
    have hy' := (N.aa3 y hy.1).2
    rw [oQ] at hx' hy'
    apply abs_le.mpr
    constructor <;> linarith [hx'.1, hx'.2, hy'.1, hy'.2]
  have hbound : N.scale * Real.sqrt (1 + N.epsilon) *
      (|(N.dD y).2 - (N.dD x).2| +
        Real.sqrt 2 * (Real.pi + 1)) ≤
      (8 * Real.pi + 4 * epsilon⁻¹ + 4) * N.scale := by
    calc
      _ ≤ N.scale * 2 * (2 * epsilon⁻¹ + 2 * (Real.pi + 1)) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hroot N.iO.le
        · exact add_le_add mJ (mul_le_mul_of_nonneg_right lCX (by positivity))
        · positivity
        · exact mul_nonneg N.iO.le (by norm_num)
      _ ≤ (8 * Real.pi + 4 * epsilon⁻¹ + 4) * N.scale := by
        nlinarith [mul_pos Real.pi_pos N.iO]
  have cQ : (8 * Real.pi + 4 * epsilon⁻¹ + 4) * N.scale <
      R * a5L K S.center ^ (-1 / 2 : ℝ) := jg.symm ▸ G.jKf
  exact (N.v71 hx hy).trans_lt
    (ENNReal.ofReal_lt_ofReal_iff G.c1Z |>.mpr (hbound.trans_lt cQ))
theorem jKi
    (aaW : N.lK = G.b9.adU.lK)
    {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    G.b9.adU.lK ⊆ N.region a b := by
  intro x hx
  have h := (N.aDr x).mp (aaW.symm ▸ hx)
  exact ⟨h.1, h.2.symm ▸ ha, h.2.symm ▸ hb⟩
theorem v78
    (aaW : N.lK = G.b9.adU.lK)
    {a b : ℝ} (ha : a < 0) (hb : 0 < b) {x : M} (hx : x ∈ G.inside) :
    ∃ y ∈ G.b9.adU.lK,
      adk (K.flow.metric 0) (G.inside ∪ N.region a b) x y ≤
        (K.flow.metric 0).edist x y ∧
      ((K.flow.metric 0).edist x y).toReal ≤
        ((K.flow.metric 0).edist x G.b9.adU.center).toReal := by
  have cW : (frontier (closure G.inside)).Nonempty :=
    G.bJb ▸
      ⟨G.b9.adU.center, G.b9.adU.aay⟩
  obtain ⟨y, hy, hL, iJ, γ, hγ0, hγL, ow, oM, _, lU⟩ :=
    (K.flow.metric 0).n9s
      (K.complete 0 le_rfl) G.gCN cW (G.bF3.symm ▸ hx)
  have dRO := G.bJb ▸ hy
  refine ⟨y, dRO, ?_, iJ G.b9.adU.center
    (G.bJb ▸ G.b9.adU.aay)⟩
  have hmap : MapsTo γ (Icc 0 ((K.flow.metric 0).edist x y).toReal)
      (G.inside ∪ N.region a b) := by
    intro t ht
    rcases lt_or_eq_of_le ht.2 with hlt | heq
    · exact Or.inl (G.bF3 ▸ lU ⟨ht.1, hlt⟩)
    · rw [heq, hγL]
      exact Or.inr (G.jKi N aaW ha hb dRO)
  have abf := lCY (K.flow.metric 0) hL
    (ow.contMDiffOn.of_le (by simp)) hγ0 hγL hmap
  apply abf.trans_eq
  rw [(K.flow.metric 0).cPA oM]
  simp only [ENNReal.ofReal_one, sub_zero, one_mul,
    ENNReal.ofReal_toReal ((K.flow.metric 0).edist_ne_top x y)]
theorem pbe
    (oQ : N.epsilon = epsilon) (jg : N.scale = G.b9.adU.scale)
    (aaW : N.lK = G.b9.adU.lK)
    {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    {x : M} (hx : x ∈ G.inside ∪ N.region a b) :
    adk (K.flow.metric 0) (G.inside ∪ N.region a b)
      x G.b9.adU.center <
        ENNReal.ofReal ((4 * R) * a5L K S.center ^ (-1 / 2 : ℝ)) := by
  have hcenter := G.jKi N aaW ha hb
    G.b9.adU.aay
  have ach {y : M} (hy : y ∈ N.region a b) :
      adk (K.flow.metric 0) (G.inside ∪ N.region a b)
        y G.b9.adU.center <
      ENNReal.ofReal (R * a5L K S.center ^ (-1 / 2 : ℝ)) :=
    (paZ (K.flow.metric 0) subset_union_right).trans_lt
      (G.v77 N oQ jg hy hcenter)
  rcases hx with hx | hx
  · obtain ⟨y, hy, abf, iJ⟩ :=
      G.v78 N aaW ha hb hx
    have apn := (ENNReal.lt_ofReal_iff_toReal_lt
      ((K.flow.metric 0).edist_ne_top S.center x)).mp (G.c1g_ball (Or.inl hx))
    have adp := (K.flow.metric 0).toReal_edist_triangle x S.center G.b9.adU.center
    have bdS : ((K.flow.metric 0).edist S.center G.b9.adU.center).toReal =
        R * a5L K S.center ^ (-1 / 2 : ℝ) := G.b9.bhz ▸ G.lCZ
    rw [bdS] at adp
    have hcomm : (K.flow.metric 0).edist x S.center = (K.flow.metric 0).edist S.center x := by
      let := (K.flow.metric 0).toMetricSpace
      exact edist_comm x S.center
    rw [hcomm] at adp
    have hdist : (K.flow.metric 0).edist x y <
        ENNReal.ofReal ((3 * R) * a5L K S.center ^ (-1 / 2 : ℝ)) :=
      (ENNReal.lt_ofReal_iff_toReal_lt ((K.flow.metric 0).edist_ne_top x y)).mpr (by nlinarith)
    have hsum := ENNReal.add_lt_add (abf.trans_lt hdist)
      (ach (G.jKi N aaW ha hb hy))
    apply (jKg (K.flow.metric 0)).trans_lt
    convert hsum using 1
    rw [← ENNReal.ofReal_add (by nlinarith [G.c1Z]) G.c1Z.le]
    congr 1
    ring
  · apply (ach hx).trans_le
    apply ENNReal.ofReal_le_ofReal
    nlinarith [G.c1Z]
theorem v75
    (oQ : N.epsilon = epsilon) (jg : N.scale = G.b9.adU.scale)
    (aaW : N.lK = G.b9.adU.lK)
    {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    aog (K.flow.metric 0) (G.inside ∪ N.region a b) <
      ENNReal.ofReal ((9 * R) * a5L K S.center ^ (-1 / 2 : ℝ)) := by
  have hdiam : aog (K.flow.metric 0) (G.inside ∪ N.region a b) ≤
      ENNReal.ofReal ((8 * R) * a5L K S.center ^ (-1 / 2 : ℝ)) := by
    apply sSup_le
    rintro _ ⟨⟨x, y⟩, rfl⟩
    have hx := G.pbe N oQ jg aaW ha hb x.property
    have hy := G.pbe N oQ jg aaW ha hb y.property
    rw [pa0] at hy
    apply (jKg (K.flow.metric 0)).trans
    have hsum := add_le_add hx.le hy.le
    convert hsum using 1
    rw [← ENNReal.ofReal_add (by nlinarith [G.c1Z])
      (by nlinarith [G.c1Z])]
    congr 1
    ring
  apply hdiam.trans_lt
  apply ENNReal.ofReal_lt_ofReal_iff (by nlinarith [G.c1Z]) |>.mpr
  nlinarith [G.c1Z]
end PoincareMT.aFB.Positive.a9e
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.aFB.Positive
theorem v7X
    (P : a6Q.{u}) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {M : Type u} [Qa M]
        [Qg (Qc ℝ (Fin 3)) M]
        [Qh (𝓡 3) ∞ M] [Qf M] [Qk M]
        [T2Space M] [T3Space M] [SecondCountableTopology M] [ConnectedSpace M]
        (K : oz 3 M) (S : RiemannianMetric.aHG (K.flow.metric 0))
        {epsilon D : ℝ} (G : a9e K S epsilon D R),
        ¬ Qe (univ : Set M) →
        aog (K.flow.metric 0) (G.inside ∪ G.b9.adU.carrier) <
          ENNReal.ofReal (C * aem (K.flow.metric 0) (K.flow.connection 0)
            (G.inside ∪ G.b9.adU.carrier) ^ (-1 / 2 : ℝ)) := by
  obtain ⟨A, hA, hscalar⟩ := jKh P (show 0 < 2 * R by positivity)
  have agt : 0 < A := zero_lt_one.trans hA
  refine ⟨(9 * R) * A ^ (1 / 2 : ℝ), by positivity, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K S epsilon D G amp
  have hpos (x : M) : 0 < (K.flow.connection 0).aF x := by
    obtain ⟨N⟩ := P.normalization M K x 0 le_rfl
    exact N.baS ▸ N.iO
  obtain ⟨agR, c11⟩ := G.gCO hpos (fun x hx =>
    (hscalar K S.center amp x (G.c1g_ball hx)).2.le)
  have aoK := Real.rpow_le_rpow_of_nonpos agR c11
    (show (-1 / 2 : ℝ) ≤ 0 by norm_num)
  have hcancel : A ^ (1 / 2 : ℝ) *
      (A * (K.flow.connection 0).aF S.center) ^ (-1 / 2 : ℝ) =
        (K.flow.connection 0).aF S.center ^ (-1 / 2 : ℝ) := by
    rw [Real.mul_rpow agt.le (hpos S.center).le, ← mul_assoc, ← Real.rpow_add agt]
    norm_num
  have hm := mul_le_mul_of_nonneg_left aoK (Real.rpow_pos_of_pos agt (1 / 2 : ℝ)).le
  rw [hcancel] at hm
  apply G.aPT.trans_le
  apply ENNReal.ofReal_le_ofReal
  simpa only [mul_assoc, a5L] using
    mul_le_mul_of_nonneg_left hm (show 0 ≤ 9 * R by positivity)
end PoincareMT.aFB.Positive
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.aFB.Positive.a9e
variable {M : Type u} [Qa M]
  [Qg (Qc ℝ (Fin 3)) M]
  [Qh (𝓡 3) ∞ M] [Qf M] [Qk M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [ConnectedSpace M]
  {K : oz 3 M}
  {S : RiemannianMetric.aHG (K.flow.metric 0)} {epsilon D R : ℝ}
  (G : a9e K S epsilon D R)
theorem v8t :
    ∃ b : Qb (Qc ℝ (Fin 3)) M,
      Metric.closedBall 0 1 ⊆ b.source ∧
      closure G.inside ⊆ b.target ∧
      Qi (𝓡 3) (𝓡 3) ∞ b b.source ∧
      Qi (𝓡 3) (𝓡 3) ∞ b.symm b.target ∧
      b '' Metric.closedBall 0 1 = closure G.inside ∧
      b '' Metric.ball 0 1 = G.inside ∧
      b '' Metric.sphere 0 1 = G.b9.adU.lK := by
  obtain ⟨Omega⟩ := G.v8w
  obtain ⟨b, hbs, hbt, hb, hbi, daC⟩ := Omega.jKr
    (fun p : aZ =>
      S.euclidean.symm (G.b9.adU.cO (p, 0)))
    G.v8y G.v8z
  let e := S.euclidean.toHomeomorph.toOpenPartialHomeomorph
  let c := b.trans e
  have hcs : Metric.closedBall 0 1 ⊆ c.source := fun x hx => ⟨hbs hx, mem_univ _⟩
  have hci : c '' Metric.closedBall 0 1 = closure G.inside := by
    change (S.euclidean ∘ b) '' Metric.closedBall 0 1 = closure G.inside
    simp only [Function.comp_def]
    rw [← Set.image_image (⇑S.euclidean) (⇑b), daC,
      G.pbt, Set.image_image]
    simp only [S.euclidean.apply_symm_apply, image_id']
  refine ⟨c, hcs, ?_, ?_, ?_, hci, ?_, ?_⟩
  · intro x hx
    refine ⟨mem_univ _, ?_⟩
    apply hbt
    rw [G.pbt]
    exact mem_image_of_mem _ hx
  · exact S.euclidean.contMDiff.comp_contMDiffOn (hb.mono (fun x hx => hx.1))
  · exact hbi.comp S.euclidean.symm.contMDiff.contMDiffOn (fun x hx => hx.2)
  · rw [c.cbD hcs hci, G.bF3]
  · rw [c.bF5 hcs hci, G.bJb]
end PoincareMT.aFB.Positive.a9e
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF
theorem vjK :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 10000 : ℝ) ∧
      ∀ {epsilon C A D₀ D : ℝ} (E : amR.{u} epsilon C A D₀ D)
        (S : a70 E),
        0 < E.flow.scalar ⟨E.time, E.basepoint⟩ → epsilon ≤ l8 →
          ∃ (L : cgz S) (B : aaz (E.flow.metric E.time) epsilon),
            B.shape = ae6.finite 0 (L.nodes.length - 1) ∧
            B.b9 = ca9 (L.nodes.map Prod.snd) (L.nodes.head L.nonempty).2 ∧
            B.axq = S.cover.vP ∧
            ∃ T : auu (E.flow.metric E.time) S.cover.X,
              T.epsilon = epsilon ∧ HEq T.chain B ∧ T.carrier = B.aeA := by
  obtain ⟨bg9, hCpos, cz5, hC⟩ := voO.{u}
  obtain ⟨byq, aIi, _, hT⟩ :=
    aaz.voX.{u}
  refine ⟨min bg9 byq, lt_min hCpos aIi,
    (min_le_left _ _).trans cz5, ?_⟩
  intro epsilon C A D₀ D E S hbase cQ
  obtain ⟨L, B, hshape, ach, hsource, hcover⟩ :=
    hC E S hbase (cQ.trans (min_le_left _ _))
  obtain ⟨T, oQ, hchain, o7⟩ := hT B
    (cQ.trans (min_le_right _ _)) 0 (L.nodes.length - 1) hshape S.cover.X hcover
  exact ⟨L, B, hshape, ach, hsource, T, oQ, hchain, o7⟩
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.a2u.smooth PoincareMT.a2u.charts PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.a2u.measurable PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
universe u
namespace PoincareMT
theorem lGO
    (jo : kD.{u}) : b6A.{u} := by
  exact wmq jo
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
theorem xEI
    (P : alX.{u}) (S : afB.{u})
    (B : aG5.{u} S.setup.C)
    (p : afC S.constants) (hp : S.avL p)
    {theta v : ℝ} (lX : theta < 1) (hv : v ∈ Icc 0 theta)
    (z : cZ) :
    ∃ A0 adu aUR Q0 : ℝ, ∃ V : Set cZ,
      0 < A0 ∧ 0 < adu ∧ 0 < aUR ∧ 0 < Q0 ∧ IsOpen V ∧ z ∈ V ∧
      ∀ A : ℝ, A0 ≤ A → ∀ eta : ℝ, 0 < eta → eta ≤ adu →
      ∀ nO : ℝ, 0 < nO → nO ≤ p.r (Fin.last p.i) →
        ∃ cutoff : ℝ, 0 < cutoff ∧ cutoff ≤ p.Delta (Fin.last p.i) ∧
        ∀ (F : kW.{u}) (O : adG F),
          O.H ≤ wO (p.i + 1) →
        ∀ prior : apF p F O,
          ayj F → ai7 F →
          aJk p F O nO cutoff →
          (∀ b ∈ abg O ∩ aOG p,
            F.parameters.delta b ≤ cutoff) →
        ∀ (t : ℝ) (hT : t ∈ F.lG),
        ∀ [Nonempty (F.slice t).carrier], ∀ (i : Fin (F.event t hT).w6)
          (J : Set ℝ)
          (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J
            ((F.metric t).ball ((F.event t hT).caps i).tip (A * F.parameters.h t)))
          (initial : asT F t hT i A),
          atT F
            (O.aUS prior.alW).anT A eta e initial.chart →
        ∀ hzero : (0 : ℝ) ∈ J,
          (∀ y ∈ (F.metric t).ball ((F.event t hT).caps i).tip (A * F.parameters.h t),
            HEq (e.forward 0 hzero y) y) →
          0 < F.parameters.h t →
        ∀ (s : ℝ) (hs : s ∈ J), s ∈ Icc 0 theta → Icc 0 s ⊆ J →
          |s - v| < aUR → ∀ z' ∈ V,
          let base := t + s / ((F.parameters.h t)⁻¹ ^ 2)
          let x := e.forward s hs (initial.chart z')
          let Q := (F.connection base).aF x
          base ∈ Ico (wO p.i) O.H → Q0 ≤ Q → nO⁻¹ ^ 2 ≤ Q →
          apl F (abg O ∩ Iio base) nO →
          ajR F base x S.setup.epsilon S.setup.C := by
  rcases pKM S lX hv z with hcap | ach | hN
  · obtain ⟨N⟩ := hcap
    obtain ⟨A0, adu, aUR, V, hA0, aqQ, ecy, hV, hzV, transfer⟩ :=
      pKm S lX hv N
    refine ⟨A0, adu, aUR, 1, V, hA0, aqQ, ecy, zero_lt_one, hV, hzV, ?_⟩
    intro A hA eta jh auU nO _hrNext _hrLast
    refine ⟨p.Delta (Fin.last p.i), p.cna _, le_rfl, ?_⟩
    intro F O _hH prior _hadmissible _hpinch _next _overlap t hT hn i J e initial
      comparison _hzero _based hh s hs hst _hJ iJ z' hz'
    dsimp only
    intro _hbase _hlarge _hthreshold _hearlier
    have z5 : F.n5 = S.n5 := by
      rw [prior.alW, hp.ayk]
      exact S.brb
    have bjw : HEq p.setup.anT S.apM.agW.flow := by
      rw [hp.ayk]
      exact S.b6Y
    have oq := (Proofs.wI.b2q O prior.alW).trans bjw
    exact transfer A hA F z5 _ oq t hT hn i J _ e initial eta jh auU
      comparison hh s hs hst.2 iJ z' hz'
  · obtain ⟨N⟩ := ach
    have he := S.setup.epsilon_pos
    have cQ : S.setup.epsilon ≤ 1 / 200 :=
      S.setup.a3g.trans (min_le_left _ _)
    have hge : S.aiz.beta * S.setup.epsilon / 3 < S.setup.epsilon := by
      nlinarith only [he, mul_lt_mul_of_pos_right S.aiz.c2q he]
    obtain ⟨A0, adu, aUR, V, hA0, aqQ, ecy, hV, hzV, transfer⟩ :=
      pKr
        S.apM.agW S.setup.C lX hv N hge (by linarith)
    refine ⟨A0, adu, aUR, 1, V, hA0, aqQ, ecy, zero_lt_one, hV, hzV, ?_⟩
    intro A hA eta jh auU nO _hrNext _hrLast
    refine ⟨p.Delta (Fin.last p.i), p.cna _, le_rfl, ?_⟩
    intro F O _hH prior _hadmissible _hpinch _next _overlap t hT hn i J e initial
      comparison _hzero _based hh s hs hst hJ iJ z' hz'
    dsimp only
    intro _hbase _hlarge _hthreshold _hearlier
    have z5 : F.n5 = S.n5 := by
      rw [prior.alW, hp.ayk]
      exact S.brb
    have bjw : HEq p.setup.anT S.apM.agW.flow := by
      rw [hp.ayk]
      exact S.b6Y
    have oq := (Proofs.wI.b2q O prior.alW).trans bjw
    exact transfer A hA F z5 _ oq t hT hn i J _ e initial eta jh auU
      comparison hh s hs hst.2 hJ iJ z' hz'
  · obtain ⟨N, hdisjoint, tO, _hscalar⟩ := hN
    obtain ⟨As, es, ns, Qs, Vs, hAs, hes, hns, hQs, hVs, xE3, short⟩ :=
      pGZ
        P S B p hp lX hv N hdisjoint tO
    obtain ⟨Al, el, nl, Ql, Vl, hAl, hel, hnl, hQl, hVl, xE5, long⟩ :=
      xAH
        P S p hp lX hv N hdisjoint tO
    refine ⟨max As Al, min es el, min ns nl, max Qs Ql, Vs ∩ Vl,
      hAs.trans_le (le_max_left _ _), lt_min hes hel, lt_min hns hnl,
      hQs.trans_le (le_max_left _ _), hVs.inter hVl, ⟨xE3, xE5⟩, ?_⟩
    intro A hA eta jh auU nO aqL akr
    obtain ⟨ds, hds, xE6, xE7⟩ := short A ((le_max_left _ _).trans hA)
      eta jh (auU.trans (min_le_left _ _)) nO aqL akr
    obtain ⟨dl, hdl, _hdlLast, xE8⟩ := long A ((le_max_right _ _).trans hA)
      eta jh (auU.trans (min_le_right _ _)) nO aqL akr
    refine ⟨min ds dl, lt_min hds hdl, (min_le_left _ _).trans xE6, ?_⟩
    intro F O hH prior aGd ab5 next overlap t hT hn i J e initial
      comparison hzero based hh s hs hst hJ iJ z' hz'
    dsimp only
    intro hbase abo ap3 aXo
    let base := t + s / ((F.parameters.h t)⁻¹ ^ 2)
    let x := e.forward s hs (initial.chart z')
    let Q := (F.connection base).aF x
    have hQ : 0 < Q := hQs.trans_le ((le_max_left _ _).trans abo)
    have aoM : 0 ≤ Q * (base - t) := by
      have hbt : 0 ≤ base - t := by
        dsimp only [base]
        simpa only [add_sub_cancel_left] using div_nonneg hst.1 (sq_nonneg _)
      exact mul_nonneg hQ.le hbt
    by_cases hunit : Q * (base - t) ≤ 1
    · exact xE7 F O hH prior aGd ab5
        (next.bwg (min_le_left _ _))
        (fun b hb => (overlap b hb).trans (min_le_left _ _)) t hT i J e initial
        comparison hzero based hh s hs hst hJ (iJ.trans_le (min_le_left _ _))
        z' hz'.1 hbase ((le_max_left _ _).trans abo) ap3 aXo ⟨aoM, hunit⟩
    · exact xE8 F O hH prior aGd ab5
        (next.bwg (min_le_right _ _))
        (fun b hb => (overlap b hb).trans (min_le_right _ _)) t hT i J e initial
        comparison hzero based hh s hs hst hJ (iJ.trans_le (min_le_right _ _))
        z' hz'.2 hbase ((le_max_right _ _).trans abo) ap3 aXo
        (le_of_not_ge hunit)
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ENNReal Manifold ContDiff Topology
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Bilin" => E →L[ℝ] E →L[ℝ] ℝ
private noncomputable local instance afgG :
    Qd (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance afgH :
    Qj ℝ (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
private noncomputable local instance afgI :
    Qd Bilin := ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance afgJ :
    Qj ℝ Bilin := ContinuousLinearMap.toNormedSpace
variable (F : ℕ → kW.{u}) (W : ∀ k, al9 (F k))
  (history : ∀ k, apc (W k)) (zG : ℕ → ℝ)
  (ajo : ∀ k, zG k ∈ (history k).generalized.interval)
  (ajD : ∀ k, ((history k).generalized.slice (zG k)).carrier)
  (al4 : ∀ k, 0 < ((F k).connection (zG k)).aF
    ((history k).history.forward (zG k) (ajo k) (ajD k)))
  (alf : Tendsto (fun k => ((F k).connection (zG k)).aF
    ((history k).history.forward (zG k) (ajo k) (ajD k))) atTop atTop)
variable {H : ℝ≥0∞} (G : ab9
  (aDa F W history zG ajo ajD al4 alf)
  (acV H))
private local instance afgK : Qa G.limit.carrier.carrier :=
  G.limit.carrier.topologicalSpace
private local instance afgL : Qg E G.limit.carrier.carrier :=
  G.limit.carrier.chartedSpace
private local instance afgM : Qh (𝓡 3) ∞ G.limit.carrier.carrier :=
  G.limit.carrier.isManifold
private local instance afgN : Qf G.limit.carrier.carrier :=
  G.limit.carrier.measurableSpace
private local instance afgO : Qk G.limit.carrier.carrier :=
  G.limit.carrier.borelSpace
private local instance afgP : T2Space G.limit.carrier.carrier :=
  G.limit.carrier.t2Space
private local instance afgQ : T3Space G.limit.carrier.carrier :=
  G.limit.carrier.t3Space
private local instance afgR :
    SecondCountableTopology G.limit.carrier.carrier := G.limit.carrier.abd
private local instance afgS : ConnectedSpace G.limit.carrier.carrier :=
  G.limit.connectedSpace
local notation "U" => (fun j : ℕ => TopologicalSpace.Opens.mk
  (G.exhaustion.space j) (G.exhaustion.ak0 j))
theorem xOl
    (P : alX.{u}) (a5S : afB.{u})
    (r : ℕ → ℝ)
    (hfloor : ∀ k, (r k)⁻¹ ^ 2 ≤
      (aDa F W history zG ajo
        ajD al4 alf).scale k)
    (bm6 : ∀ k, (F k).parameters.epsilon = a5S.setup.epsilon)
    (hC : ∀ k, (F k).parameters.C = a5S.setup.C)
    (axr : ∀ k, apl (F k) (Ico 0 (zG k)) (r k))
    (hfinite : H ≠ ⊤) (d K : ℕ → ℝ) (hd : ∀ j, 0 < d j)
    (hc : ∀ j, -H.toReal + d j / 4 ∈ acV H)
    (A : ∀ j, ℕ → bY 3 (U j) (Icc (-(H.toReal + d j / 2)) 0))
    (adD :
      let seq := aDa F W history zG ajo
        ajD al4 alf
      ∀ j, ∀ᶠ k : ℕ in atTop,
        ∃ hI : Icc (-H.toReal + d j / 4) 0 ⊆ Icc (-G.exhaustion.time k) 0,
          G.exhaustion.space j ⊆ G.exhaustion.space k ∧
          ∃ (b : ℝ) (hb : b < -(H.toReal + d j / 2)),
            ∃ e : rJ (F (G.subsequence k)) G.limit.rS
                (zG (G.subsequence k)) (seq.scale (G.subsequence k))
                (Icc b 0) (G.exhaustion.space j),
              (∀ s (hs : s ∈ Icc (-H.toReal + d j / 4) 0) (hs' : s ∈ Icc b 0),
                ∀ x ∈ G.exhaustion.space j,
                  e.forward s hs' x = (history (G.subsequence k)).history.forward
                    (zG (G.subsequence k) + s / seq.scale (G.subsequence k))
                    (bei G k s (hI hs))
                    ((G.embedding k).forward s (hI hs) x)) ∧
              (∀ s (hs : s ∈ Icc b 0), ∀ x ∈ G.exhaustion.space j,
                |((F (G.subsequence k)).connection (zG (G.subsequence k) +
                  s / seq.scale (G.subsequence k))).iQ (e.forward s hs x)| ≤
                    K j * seq.scale (G.subsequence k)) ∧
              (∀ s ∈ Icc (-(H.toReal + d j / 2)) 0, ∀ x : U j,
                |((A j k).connection s).iQ x| ≤ K j) ∧
              (∀ s (hs : s ∈ Icc (-(H.toReal + d j / 2)) 0) (x : U j),
                ∀ v w : TangentSpace (𝓡 3) x,
                  ((A j k).metric s).inner x v w = e.abL s
                    ⟨hb.le.trans hs.1, hs.2⟩ x.val
                    (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U j → G.limit.rS.carrier) x v)
                    (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U j → G.limit.rS.carrier) x w)) ∧
              ∀ s (_hs : s ∈ Icc (-(H.toReal + d j / 2)) 0)
                (hs' : s ∈ Icc (-G.exhaustion.time k) 0) (x : U j),
                ∀ v w : TangentSpace (𝓡 3) x,
                  ((A j k).metric s).inner x v w = (G.embedding k).abL s hs' x.val
                    (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U j → G.limit.rS.carrier) x v)
                    (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U j → G.limit.rS.carrier) x w))
    (j N : ℕ → ℕ) (hj : ∀ m, closure (G.exhaustion.space m) ⊆ G.exhaustion.space (j m))
    (R ρ : ∀ m, Fin (N m + 1) → ℝ) (hρR : ∀ m i, ρ m i < R m i)
    (Φ : ∀ m, Fin (N m + 1) → PartialDiffeomorph (𝓡 3) (𝓡 3) E (U (j m)) ∞)
    (hsource : ∀ m i, (Φ m i).source = Metric.ball 0 (R m i))
    (hcover : ∀ m, closure (G.exhaustion.space m) ⊆
      ⋃ i, (fun z : E => (Φ m i z).val) '' Metric.ball 0 (ρ m i))
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (B : ∀ m, Fin (N m + 1) → ℝ × E → Bilin)
    (hB : ∀ m i, ContDiffOn ℝ ∞ (B m i)
      (Ioo (-((3 * d (j m) / 4) / 2)) 0 ×ˢ Metric.ball 0 (ρ m i)))
    (qO : ∀ m i order C, IsCompact C →
      C ⊆ Ioo (-((3 * d (j m) / 4) / 2)) 0 ×ˢ Metric.ball 0 (ρ m i) →
        TendstoUniformlyOn (fun k => iteratedFDeriv ℝ order (fun p : ℝ × E =>
          ((A (j m) (σ k)).metric (p.1 + (-H.toReal + d (j m) / 4))).c7
            (Φ m i) p.2)) (iteratedFDeriv ℝ order (B m i)) atTop C)
    (gE : RiemannianMetric 3 G.limit.rS.carrier) (DE : aO gE)
    (hcomplete : mC gE) (yZ : ∀ x, DE.aaO x)
    (hinner : ∀ m i, EqOn (fun z => B m i (-d (j m) / 4, z))
      (gE.c7 (fun z : E => (Φ m i z).val)) (Metric.ball 0 (ρ m i)))
    (hconnected : ∀ m, ConnectedSpace (U m))
    (L : ∀ m, bY 3 (U m) (Icc (-(d (j m) / 32)) 0))
    (d7 : ∀ m (x : U m) (v w : E), ((L m).metric 0).inner x v w = gE.inner x.val v w)
    (dUH : ∀ m t, t ∈ Icc (-(d (j m) / 32)) 0 → ∀ x,
      ((L m).connection t).aaO x)
    (a4A : ∀ x y z : G.limit.rS.carrier, ∃ m,
      x ∈ U m ∧ y ∈ U m ∧ z ∈ U m) :
    let seq := aDa F W history zG ajo
      ajD al4 alf
    ∃ η : ℕ → ℕ, StrictMono η ∧ StrictMono (fun k => G.subsequence (σ (η k))) ∧
      ∃ ψ : ∀ k, PartialDiffeomorph (𝓡 3) (𝓡 3) G.limit.rS.carrier
          ((F (G.subsequence (σ (η k)))).slice
            (zG (G.subsequence (σ (η k))) +
              -H.toReal / seq.scale (G.subsequence (σ (η k))))).carrier ∞,
        (∀ k, (ψ k).source = G.exhaustion.space k) ∧
        (∀ k, 0 < seq.scale (G.subsequence (σ (η k))) ∧
          zG (G.subsequence (σ (η k))) + -H.toReal / seq.scale (G.subsequence (σ (η k))) ∈
            (F (G.subsequence (σ (η k)))).vO ∧
          zG (G.subsequence (σ (η k))) + -H.toReal / seq.scale (G.subsequence (σ (η k))) ∈
            Ico 0 (zG (G.subsequence (σ (η k))))) ∧
        ∃ cb1 : ℝ, 0 < cb1 ∧ (∀ x, DE.iQ x ≤ cb1) ∧
        let ix9 := 2 * max 1 (3 * cb1)
        1 ≤ ix9 ∧ ∀ radius : ℝ, 0 < radius →
          let ddJ := (G.limit.flow.metric 0).ball G.limit.base radius
          ∀ᶠ k : ℕ in atTop, ddJ ⊆ G.exhaustion.space (σ (η k)) ∧
            ∃ e0 : rJ (F (G.subsequence (σ (η k)))) G.limit.rS
                (zG (G.subsequence (σ (η k)))) (seq.scale (G.subsequence (σ (η k))))
                (Icc (-H.toReal) 0) ddJ,
              EqOn (ψ k) (e0.forward (-H.toReal)
                ⟨le_rfl, neg_nonpos.mpr ENNReal.toReal_nonneg⟩) ddJ ∧
              (∀ s (hs : s ∈ Icc (-H.toReal) 0)
                (hsG : s ∈ Icc (-G.exhaustion.time (σ (η k))) 0), ∀ x ∈ ddJ,
                e0.forward s hs x = (history (G.subsequence (σ (η k)))).history.forward
                  (zG (G.subsequence (σ (η k))) + s / seq.scale (G.subsequence (σ (η k))))
                  (bei G (σ (η k)) s hsG)
                  ((G.embedding (σ (η k))).forward s hsG x)) ∧
              (∀ s (hs : s ∈ Icc (-H.toReal) 0)
                (hsG : s ∈ Icc (-G.exhaustion.time (σ (η k))) 0), ∀ x ∈ ddJ,
                ∀ v w : TangentSpace (𝓡 3) x,
                  e0.abL s hs x v w =
                    (G.embedding (σ (η k))).abL s hsG x v w) ∧
              (∀ x ∈ ddJ,
                ((F (G.subsequence (σ (η k)))).connection
                  (zG (G.subsequence (σ (η k))) +
                    -H.toReal / seq.scale (G.subsequence (σ (η k))))).aF
                  (e0.forward (-H.toReal) ⟨le_rfl, neg_nonpos.mpr ENNReal.toReal_nonneg⟩ x) ≤
                    ix9 * seq.scale (G.subsequence (σ (η k)))) ∧
              (∀ x ∈ ddJ, ∀ v : TangentSpace (𝓡 3) x,
                e0.abL 0 ⟨neg_nonpos.mpr ENNReal.toReal_nonneg, le_rfl⟩ x v v ≤
                  2 * (G.limit.flow.metric 0).inner x v v) ∧
              ((⟨zG (G.subsequence (σ (η k))) + 0 / seq.scale (G.subsequence (σ (η k))),
                  e0.forward 0 ⟨neg_nonpos.mpr ENNReal.toReal_nonneg, le_rfl⟩ G.limit.base⟩ :
                  Σ t, ((F (G.subsequence (σ (η k)))).slice t).carrier) =
                ⟨zG (G.subsequence (σ (η k))),
                  (history (G.subsequence (σ (η k)))).history.forward
                    (zG (G.subsequence (σ (η k)))) (ajo (G.subsequence (σ (η k))))
                    (ajD (G.subsequence (σ (η k))))⟩) := by
  dsimp only
  obtain ⟨η, hη, hn, ψ, fYB, avE, _hinverse, atlas, _hatlasInverse,
    _hatlasDomains, _hatlasCover, _hjet, cb1, ix6, hbound, afgT, aR9, hrow⟩ :=
    xN4 F W history zG ajo ajD
      al4 alf G P a5S r hfloor bm6 hC axr hfinite d K hd hc A adD
      j N hj R ρ hρR Φ hsource hcover σ hσ B hB qO gE DE hcomplete yZ hinner
      hconnected L d7 dUH a4A
  refine ⟨η, hη, hn, ψ, fYB, avE, cb1, ix6, hbound, by linarith, ?_⟩
  intro radius aao
  apply xOm F W history zG ajo
    ajD al4 alf G σ η hσ hη j hj ψ ?_ (2 * max 1 (3 * cb1)) ?_
    radius aao
  · intro m
    filter_upwards [hrow m] with k hk
    obtain ⟨b, hb, ht, e, cJ8, _henorm, _hemetric, as4⟩ := hk
    have hbc : b ≤ -H.toReal := by linarith only [hb, hd (j m)]
    exact ⟨b, hbc, e, cJ8, as4⟩
  · intro C a1D
    filter_upwards [aR9 C a1D] with k hk
    exact hk.2
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
universe u
namespace PoincareMT.je
theorem xqJ
    (P : alX.{u}) (S : afB.{u})
    (B : aG5.{u} S.setup.C)
    (p : afC S.constants) (hp : S.avL p)
    {theta v : ℝ} (lX : theta < 1) (hv : v ∈ Icc 0 theta)
    (z : cZ) :
    ∃ A0 adu aUR Q0 : ℝ, ∃ V : Set cZ,
      0 < A0 ∧ 0 < adu ∧ 0 < aUR ∧ 0 < Q0 ∧ IsOpen V ∧ z ∈ V ∧
      ∀ A : ℝ, A0 ≤ A → ∀ eta : ℝ, 0 < eta → eta ≤ adu →
      ∀ nO : ℝ, 0 < nO → nO ≤ p.r (Fin.last p.i) →
        ∃ cutoff : ℝ, 0 < cutoff ∧ cutoff ≤ p.Delta (Fin.last p.i) ∧
        ∀ (F : kW.{u}) (O : adG F),
          O.H ≤ wO (p.i + 1) →
        ∀ prior : apF p F O,
          ayj F → ai7 F →
          aJk p F O nO cutoff →
          (∀ b ∈ abg O ∩ aOG p,
            F.parameters.delta b ≤ cutoff) →
        ∀ (t : ℝ) (hT : t ∈ F.lG),
        ∀ [Nonempty (F.slice t).carrier], ∀ (i : Fin (F.event t hT).w6)
          (J : Set ℝ)
          (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J
            ((F.metric t).ball ((F.event t hT).caps i).tip (A * F.parameters.h t)))
          (initial : asT F t hT i A),
          atT F
            (O.aUS prior.alW).anT A eta e initial.chart →
        ∀ hzero : (0 : ℝ) ∈ J,
          (∀ y ∈ (F.metric t).ball ((F.event t hT).caps i).tip (A * F.parameters.h t),
            HEq (e.forward 0 hzero y) y) →
          0 < F.parameters.h t →
        ∀ (s : ℝ) (hs : s ∈ J), s ∈ Icc 0 theta → Icc 0 s ⊆ J →
          |s - v| < aUR → ∀ z' ∈ V,
          let base := t + s / ((F.parameters.h t)⁻¹ ^ 2)
          let x := e.forward s hs (initial.chart z')
          let Q := (F.connection base).aF x
          base ∈ Ico (wO p.i) O.H → Q0 ≤ Q → nO⁻¹ ^ 2 ≤ Q →
          apl F (abg O ∩ Iio base) nO →
          Q * (base - t) ∈ Icc 0 1 →
          ajR F base x S.setup.epsilon S.setup.C := by
  exact xt2 S p hp lX hv z
    (fun N hdisjoint tO =>
      pGZ
        P S B p hp lX hv N hdisjoint tO)
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology
universe u
namespace PoincareMT.je
theorem xqM
    (P : alX.{u}) (S : afB.{u})
    (B : aG5.{u} S.setup.C)
    (N : aKm S)
    (p : afC S.constants) (hp : S.avL p)
    (A : ℕ → ℝ) (hA : ∀ j, 0 < A j)
    (pointwise : ∀ theta : ℝ, theta < 1 → ∀ v ∈ Icc 0 theta,
      ∀ z : cZ,
      ∃ A0 adu aUR Q0 : ℝ, ∃ V : Set cZ,
        0 < A0 ∧ 0 < adu ∧ 0 < aUR ∧ 0 < Q0 ∧ IsOpen V ∧ z ∈ V ∧
        ∀ A : ℝ, A0 ≤ A → ∀ eta : ℝ, 0 < eta → eta ≤ adu →
        ∀ nO : ℝ, 0 < nO → nO ≤ p.r (Fin.last p.i) →
          ∃ cutoff : ℝ, 0 < cutoff ∧ cutoff ≤ p.Delta (Fin.last p.i) ∧
          ∀ (F : kW.{u}) (O : adG F),
            O.H ≤ wO (p.i + 1) →
          ∀ prior : apF p F O,
            ayj F → ai7 F →
            aJk p F O nO cutoff →
            (∀ b ∈ abg O ∩ aOG p,
              F.parameters.delta b ≤ cutoff) →
          ∀ (t : ℝ) (hT : t ∈ F.lG),
          ∀ [Nonempty (F.slice t).carrier], ∀ (i : Fin (F.event t hT).w6)
            (J : Set ℝ)
            (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J
              ((F.metric t).ball ((F.event t hT).caps i).tip (A * F.parameters.h t)))
            (initial : asT F t hT i A),
            atT F
              (O.aUS prior.alW).anT A eta e initial.chart →
          ∀ hzero : (0 : ℝ) ∈ J,
            (∀ y ∈ (F.metric t).ball ((F.event t hT).caps i).tip (A * F.parameters.h t),
              HEq (e.forward 0 hzero y) y) →
            0 < F.parameters.h t →
          ∀ (s : ℝ) (hs : s ∈ J), s ∈ Icc 0 theta → Icc 0 s ⊆ J →
            |s - v| < aUR → ∀ z' ∈ V,
            let base := t + s / ((F.parameters.h t)⁻¹ ^ 2)
            let x := e.forward s hs (initial.chart z')
            let Q := (F.connection base).aF x
            base ∈ Ico (wO p.i) O.H → Q0 ≤ Q → nO⁻¹ ^ 2 ≤ Q →
            apl F (abg O ∩ Iio base) nO →
            Q * (base - t) ∈ Icc 0 1 →
            ajR F base x S.setup.epsilon S.setup.C)
    (hno : ¬ Nonempty (bMu p (Classical.choice (N.induction p hp)))) :
    ∃ kappa : ℝ, 0 < kappa ∧ ∃ tau K : ℕ → ℝ,
      (∀ j, 0 < tau j ∧ tau j ≤ 1 ∧ 0 < K j) ∧
      ∀ c : ℕ → ℝ, (∀ n, 0 < c n) →
      ∃ (n0 : ℕ) (r delta : ℕ → ℝ) (F : ℕ → kW.{u})
        (O : ∀ n, adG (F n)) (t : ℕ → ℝ)
        (W : ∀ n, al9 (F n))
        (H : ∀ n, apc (W n))
        (ht : ∀ n, t n ∈ (H n).generalized.interval)
        (y : ∀ n, ((H n).generalized.slice (t n)).carrier),
      ∃ (al4 : ∀ n, 0 < ((F n).connection (t n)).aF
          ((H n).history.forward (t n) (ht n) (y n)))
        (alf : Tendsto (fun n => ((F n).connection (t n)).aF
          ((H n).history.forward (t n) (ht n) (y n))) atTop atTop),
        Tendsto r atTop (𝓝 0) ∧ Tendsto delta atTop (𝓝 0) ∧
        (∀ n, r n = p.r (Fin.last p.i) / ((n + n0 : ℕ) + 1 : ℝ) ∧
          (W n).interval = Icc 0 (t n) ∧
          0 < r n ∧ r n ≤ p.r (Fin.last p.i) ∧
          0 < delta n ∧ delta n ≤ c (n + n0) ∧
          delta n ≤ (Classical.choice (N.induction p hp)).cutoff (r n) ∧
          bMw p (O n) ∧ apF p (F n) (O n) ∧
          ayj (F n) ∧ ai7 (F n) ∧
          aIo (F n) (abg (O n)) ∧
          aJk p (F n) (O n) (r n) (delta n) ∧
          (∀ s ∈ abg (O n) ∩
            Ico (wO (p.i - 1)) (O n).H, (F n).parameters.delta s ≤ delta n) ∧
          t n ∈ Ico (wO p.i) (O n).H ∧
          t n = sInf (Proofs.je.cCi (F n) (O n) (r n)) ∧
          apl (F n) (Ico 0 (t n)) (r n) ∧
          (r n)⁻¹ ^ 2 ≤ ((F n).connection (t n)).aF
            ((H n).history.forward (t n) (ht n) (y n)) ∧
          ¬ ajR (F n) (t n)
            ((H n).history.forward (t n) (ht n) (y n))
            (F n).parameters.epsilon (F n).parameters.C ∧
          cu2 (F n) (Icc (wO p.i - 1 / 128) (t n)) kappa
            (fun _ _ => True)) ∧
        let V := aDa F W H t ht y al4 alf
        (∃ rho v : ℝ, 0 < rho ∧ 0 < v ∧ ∀ᶠ n in atTop,
          ENNReal.ofReal (v / (Real.sqrt (V.scale n)) ^ 3) ≤
            m7 ((V.flow n).metric (V.base n).1) (V.aj2 n rho)) ∧
        ∃ sigma : ℕ → ℕ, StrictMono sigma ∧ ∀ k j, j ≤ k →
          ∃ e : rJ (F (sigma k)) ((F (sigma k)).slice (t (sigma k)))
              (t (sigma k)) (V.scale (sigma k)) (Icc (-(tau j)) 0)
              (((F (sigma k)).metric (t (sigma k))).ball
                ((H (sigma k)).history.forward (t (sigma k)) (ht (sigma k)) (y (sigma k)))
                (A j / Real.sqrt (V.scale (sigma k)))),
            (∀ hs z, z ∈ ((F (sigma k)).metric (t (sigma k))).ball
                ((H (sigma k)).history.forward (t (sigma k)) (ht (sigma k)) (y (sigma k)))
                (A j / Real.sqrt (V.scale (sigma k))) → HEq (e.forward 0 hs z) z) ∧
            ∀ s hs z, z ∈ ((F (sigma k)).metric (t (sigma k))).ball
                ((H (sigma k)).history.forward (t (sigma k)) (ht (sigma k)) (y (sigma k)))
                (A j / Real.sqrt (V.scale (sigma k))) →
              ((F (sigma k)).connection (t (sigma k) + s / V.scale (sigma k))).iQ
                (e.forward s hs z) ≤ K j * V.scale (sigma k) := by
  classical
  choose Q0 tau K hQ0 kB cnl hK factory using fun j =>
    pF2 P.towI S B p hp (hA j) pointwise
  obtain ⟨kappa, aaS, sequence⟩ :=
    Proofs.je.xrd P S B N p hp pointwise hno
  let r0 : ℕ → ℝ := fun n => p.r (Fin.last p.i) / ((n : ℝ) + 1)
  have hr0 (n : ℕ) : 0 < r0 n ∧ r0 n ≤ p.r (Fin.last p.i) :=
    Proofs.je.ivg (p.r_pos _) n
  choose d hd _hdLast ivj using fun j n =>
    factory j (r0 n) (hr0 n).1 (hr0 n).2
  refine ⟨kappa, aaS, tau, K, fun j => ⟨kB j, cnl j, hK j⟩, ?_⟩
  intro c hc
  let stages (n : ℕ) := Finset.range (n + 1)
  have chL (n : ℕ) : (stages n).Nonempty := ⟨0, by simp [stages]⟩
  let cutoff : ℕ → ℝ := fun n => min (c n) ((stages n).inf' (chL n) (fun j => d j n))
  have aix (n : ℕ) : 0 < cutoff n := by
    apply lt_min (hc n)
    exact (Finset.lt_inf'_iff (chL n)).mpr (fun j _ => hd j n)
  have ivi (n j : ℕ) (hj : j ≤ n) : cutoff n ≤ d j n := by
    exact (min_le_right _ _).trans (Finset.inf'_le (fun j => d j n)
      (show j ∈ stages n from Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
  obtain ⟨n0, r, delta, F, O, t, W, H, ht, y, al4, alf,
    fXd, fXe, data, volume⟩ := sequence cutoff aix
  let V := aDa F W H t ht y al4 alf
  have jg (n : ℕ) : ((F n).connection (t n)).aF
      ((H n).history.forward (t n) (ht n) (y n)) = V.scale n :=
    (H n).aBH (t n) (ht n) (y n)
  have agz (j : ℕ) : ∀ᶠ n in atTop,
      ∃ e : rJ (F n) ((F n).slice (t n)) (t n) (V.scale n)
          (Icc (-(tau j)) 0) (((F n).metric (t n)).ball
            ((H n).history.forward (t n) (ht n) (y n)) (A j / Real.sqrt (V.scale n))),
        (∀ hs z, z ∈ ((F n).metric (t n)).ball
            ((H n).history.forward (t n) (ht n) (y n)) (A j / Real.sqrt (V.scale n)) →
          HEq (e.forward 0 hs z) z) ∧
        ∀ s hs z, z ∈ ((F n).metric (t n)).ball
            ((H n).history.forward (t n) (ht n) (y n)) (A j / Real.sqrt (V.scale n)) →
          ((F n).connection (t n + s / V.scale n)).iQ
            (e.forward s hs z) ≤ K j * V.scale n := by
    have abo : ∀ᶠ n in atTop, Q0 j ≤ V.scale n :=
      V.bts.eventually (eventually_ge_atTop (Q0 j))
    filter_upwards [abo, eventually_ge_atTop j] with n abo hjn
    rcases data n with ⟨cJS, _hW, _hr, _hrLast, _hd, j8, _hN,
      hnext, old, aGd, ab5, _hpolicy, scales, overlap,
      hbase, _hinf, past, high, bad, _vol⟩
    have ecg : r n = r0 (n + n0) := cJS
    have hdj : delta n ≤ d j (n + n0) :=
      j8.trans (ivi (n + n0) j (hjn.trans (Nat.le_add_right n n0)))
    apply ivj j (n + n0) (F n) (O n) hnext.2 old aGd ab5
      (by rw [← ecg]; exact scales.bwg hdj)
      (fun s hs => (overlap s ⟨hs.1, hs.2.1, hs.1.2⟩).trans hdj)
      (W n) (H n) (ht n) hbase abo
    · simpa only [← ecg, ← jg n] using high
    · rw [← ecg]
      exact fun s hs hsF z hz => past s ⟨hs.1.1, hs.2⟩ hsF z hz
    · exact rfl
    · exact bad
  obtain ⟨sigma, oO, ao3⟩ := Poincare.dBC agz
  refine ⟨n0, r, delta, F, O, t, W, H, ht, y, al4, alf,
    fXd, fXe, ?_, volume, sigma, oO, ao3⟩
  intro n
  rcases data n with ⟨cJS, hW, hr, akr, hd, j8, hN,
    hnext, old, aGd, ab5, a5O, scales, overlap,
    hbase, hinf, past, high, bad, vol⟩
  exact ⟨cJS, hW, hr, akr, hd, j8.trans (min_le_left _ _), hN,
    hnext, old, aGd, ab5, a5O, scales, overlap,
    hbase, hinf, past, high, bad, vol⟩
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set TopologicalSpace
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aaz
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
theorem pWr :
    ∀ {M : Type u} [Qa M]
        [Qg (Qc ℝ (Fin 3)) M] [Qh (𝓡 3) ∞ M]
        [Qf M] [Qk M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} {ε : ℝ} (C : aaz g ε),
        ε ≤ 1 / 200 → ∀ b : ℤ, C.shape = .backward b →
        ∃ (D : Diffeomorph CylModel (𝓡 3) e8 C.aeA ∞) (r : ℝ),
          0 < r ∧
          (∀ p : e8, |p.2| < r →
            (D p : M) = (C.b9 b).cO (p.1, -p.2)) ∧
          (fun p : e8 => (D p : M)) '' {p | p.2 ≤ 0} =
            {x | x ∈ (C.b9 b).carrier ∧ 0 ≤ ((C.b9 b).dD x).2} := by
  intro M _ _ _ _ _ _ _ g ε C hε b hshape
  obtain ⟨D, T, alI, _, _, hfst, r₀, hr₀, axC⟩ := ycm C hε b hshape
  have hb : b ∈ C.shape.active := by
    rw [hshape]
    change b ≤ b
    exact le_rfl
  have hepsilon := C.aaX b hb
  have hi : 0 < ε⁻¹ := inv_pos.mpr (hepsilon ▸ (C.b9 b).epsilon_pos)
  have j8 : -(3 / 4 : ℝ) * ε⁻¹ ∈ Ioo (-(C.b9 b).reversed.epsilon⁻¹) 0 := by
    rw [d9.a26, hepsilon]
    constructor <;> linarith
  have hNU : (C.b9 b).reversed.carrier ⊆ C.aeA := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨b, hb⟩, hx⟩
  have hfst' (p : e8) :
      ((C.b9 b).reversed.dD (T p)).1 = p.1 := hfst p
  have l7E (p : e8) (hp : |p.2| < r₀) :
      (C.b9 b).reversed.dD (T p) =
        (p.1, -(3 / 4 : ℝ) * ε⁻¹ + p.2) := by
    rw [d9.bL8, axC p hp]
    apply Prod.ext
    · rfl
    · dsimp only
      ring
  obtain ⟨D', r, hr, hlocal, kF⟩ := (C.b9 b).reversed.jXC
    C.aeA hNU D T (-(3 / 4 : ℝ) * ε⁻¹) j8 alI hfst' r₀ hr₀ l7E
  refine ⟨D', r, hr, ?_, ?_⟩
  · intro p hp
    simpa only [d9.eQj] using hlocal p hp
  · simpa only [d9.bkQ, d9.bL8,
      neg_nonpos] using kF
end PoincareMT.aaz
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.aEd
theorem pRG
    {M : Type*} [Qa M] [T2Space M] {U K : Set M}
    (e : e8 ≃ₜ U) (hK : K ⊆ U)
    (cW : frontier K = (fun z : e8 => (e z : M)) '' (univ ×ˢ {0}))
    (hint : (interior K).Nonempty) : ¬ Qe K := by
  intro hc
  let f : e8 → M := fun z => e z
  have hf : Qm f := continuous_subtype_val.comp e.continuous
  have hf_inj : Function.Injective f := fun _ _ h => e.injective (Subtype.ext h)
  let K' : Set U := Subtype.val ⁻¹' K
  have hc' : Qe K' := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
    simpa only [K', image_preimage_eq_inter_range, Subtype.range_coe_subtype,
      ofPred_mem_eq, inter_eq_self_of_subset_left hK] using hc
  have ju : Qe (Prod.snd '' (e.symm '' K')) :=
    (hc'.image e.symm.continuous).image continuous_snd
  obtain ⟨B, hB⟩ := ju.bddAbove
  obtain ⟨A, hA⟩ := ju.bddBelow
  have kH {V : Set e8} (hV : IsPreconnected V)
      (kO : Disjoint V (univ ×ˢ ({0} : Set ℝ)))
      {x : M} (hx : x ∈ f '' V) (hxK : x ∈ interior K) : f '' V ⊆ K := by
    have bqC : Disjoint (f '' V) (frontier K) := by
      rw [cW]
      exact Disjoint.image kO hf_inj.injOn (subset_univ _) (subset_univ _)
    have hcover : f '' V ⊆ interior K ∪ Kᶜ := by
      intro y hy
      by_cases hky : y ∈ K
      · left
        by_contra hn
        exact disjoint_left.mp bqC hy ⟨hc.isClosed.closure_eq.symm ▸ hky, hn⟩
      · exact Or.inr hky
    rcases (hV.image f hf.continuousOn).subset_or_subset isOpen_interior
      hc.isClosed.isOpen_compl (disjoint_compl_right.mono_left interior_subset)
      hcover with h | h
    · exact h.trans interior_subset
    · exact False.elim (h hx (interior_subset hxK))
  obtain ⟨x, hx⟩ := hint
  let p := e.symm ⟨x, hK (interior_subset hx)⟩
  have hpx : f p = x := congrArg Subtype.val (e.apply_symm_apply _)
  have hnonzero : p.2 ≠ 0 := by
    intro hz
    have hxS : x ∈ frontier K := by
      rw [cW]
      exact ⟨p, ⟨mem_univ _, hz⟩, hpx⟩
    exact hxS.2 hx
  rcases lt_or_gt_of_ne hnonzero with hn | hp
  · have hsub : f '' (univ ×ˢ Iio (0 : ℝ)) ⊆ K := by
      apply kH (isPreconnected_univ.prod isPreconnected_Iio) ?_ ⟨p, ⟨mem_univ _, hn⟩, hpx⟩ hx
      exact disjoint_left.mpr fun z hz hz' => ne_of_lt hz.2 hz'.2
    let t := min A 0 - 1
    have ht : t < 0 := by dsimp [t]; linarith [min_le_right A 0]
    have hmem : t ∈ Prod.snd '' (e.symm '' K') := by
      refine ⟨(p.1, t), ⟨e (p.1, t), ?_, e.symm_apply_apply _⟩, rfl⟩
      exact hsub ⟨(p.1, t), ⟨mem_univ _, ht⟩, rfl⟩
    have hbound := hA hmem
    dsimp [t] at hbound
    linarith [min_le_left A 0]
  · have hsub : f '' (univ ×ˢ Ioi (0 : ℝ)) ⊆ K := by
      apply kH (isPreconnected_univ.prod isPreconnected_Ioi) ?_ ⟨p, ⟨mem_univ _, hp⟩, hpx⟩ hx
      exact disjoint_left.mpr fun z hz hz' => ne_of_gt hz.2 hz'.2
    let t := max B 0 + 1
    have ht : 0 < t := by dsimp [t]; linarith [le_max_right B 0]
    have hmem : t ∈ Prod.snd '' (e.symm '' K') := by
      refine ⟨(p.1, t), ⟨e (p.1, t), ?_, e.symm_apply_apply _⟩, rfl⟩
      exact hsub ⟨(p.1, t), ⟨mem_univ _, ht⟩, rfl⟩
    have hbound := hB hmem
    dsimp [t] at hbound
    linarith [le_max_left B 0]
end PoincareMT.aEd
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.zX
open aho
variable {M : Type u} [Qa M]
  [Qg (Qc ℝ (Fin 3)) M]
  [Qh (𝓡 3) ∞ M] [Qf M] [Qk M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
theorem x63
    (H : zX F T M) (g9 : kD.{u})
    (x : H.aej g9)
    (hR : H.r₀⁻¹ ^ 2 < (H.agV g9).aF x) :
    (∃ᶠ t in 𝓝[<] T, ∃ ht : t ∈ Ico H.reference.kQ T,
      ∃ N : zS F t H.epsilon,
        N.center = H.reference.forward t ht x) ∨
    (∃ᶠ t in 𝓝[<] T, ∃ ht : t ∈ Ico H.reference.kQ T,
      ∃ N : nJ (F.metric t), N.epsilon = H.epsilon ∧
        N.aan ≤ H.constant ∧ N.connection = F.connection t ∧
          H.reference.forward t ht x ∈ N.core) ∨
    (∃ᶠ t in 𝓝[<] T, ∃ ht : t ∈ Ico H.reference.kQ T,
      ∃ N : aBD (F.metric t) (F.connection t) H.constant,
        H.reference.forward t ht x ∈ N.carrier) ∨
    (∃ᶠ t in 𝓝[<] T, ∃ ht : t ∈ Ico H.reference.kQ T,
      ∃ N : amn (F.metric t) H.epsilon,
        H.reference.forward t ht x ∈ N.carrier) := by
  rw [← frequently_or_distrib, ← frequently_or_distrib, ← frequently_or_distrib]
  obtain ⟨s, bcL, hsT, adh⟩ := H.x1r g9 x hR
  apply Filter.Eventually.frequently
  filter_upwards [Ioo_mem_nhdsLT hsT] with t ht
  have aZq : t ∈ Ico H.reference.kQ T := ⟨(bcL.trans ht.1).le, ht.2⟩
  rcases (adh t aZq ht.1).2.2 with
    ⟨N, hcenter⟩ | ⟨N, hε, hC, hD, hx⟩ | ⟨N, hx⟩ | ⟨N, hx⟩
  · exact Or.inl ⟨aZq, N, hcenter⟩
  · exact Or.inr (Or.inl ⟨aZq, N, hε, hC, hD, hx⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨aZq, N, hx⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨aZq, N, hx⟩))
end PoincareMT.zX
namespace PoincareMT.aho
open byV
theorem x6T
    (g9 : kD.{u}) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
        [Qg (Qc ℝ (Fin 3)) M]
        [Qh (𝓡 3) ∞ M] [Qf M] [Qk M]
        [T2Space M] [T3Space M] [SecondCountableTopology M]
        {F : uO.{u}} {T : ℝ}
        (H : zX F T M), H.epsilon ≤ ε₀ →
        ∀ (hΩ : H.reference.anV.Nonempty) (x : H.aej g9),
          H.r₀⁻¹ ^ 2 < (H.agV g9).aF x →
          jVz (H.bA6 g9 hΩ)
              ((H.aQH g9).symm x)
              (anJ * H.epsilon) (2 * H.constant) ∨
          (∃ᶠ t in 𝓝[<] T, ∃ ht : t ∈ Ico H.reference.kQ T,
            ∃ N : nJ (F.metric t), N.epsilon = H.epsilon ∧
              N.aan ≤ H.constant ∧ N.connection = F.connection t ∧
                H.reference.forward t ht x ∈ N.core) := by
  obtain ⟨εN, hεN, cQ, ach⟩ := x6d g9
  refine ⟨min εN c28, lt_min hεN x2B,
    (min_le_left _ _).trans cQ, ?_⟩
  intro M _ _ _ _ _ _ _ _ F T H hε hΩ x hR
  have hpos : 0 < (H.agV g9).aF x :=
    (sq_nonneg _).trans_lt hR
  rcases H.x63 g9 x hR with hN | hcap | hC | aeV
  · left
    obtain ⟨N, hcenter⟩ := ach H (hε.trans (min_le_left _ _)) hΩ x hpos (by
      intro s hs
      obtain ⟨t, ⟨ht, N, hcenter⟩, aIB⟩ :=
        (hN.and_eventually (Ioo_mem_nhdsLT (max_lt H.reference.ag9 hs))).exists
      exact ⟨t, ⟨(le_max_left _ _).trans_lt aIB.1, aIB.2⟩,
        (le_max_right _ _).trans_lt aIB.1, N, hcenter⟩)
    exact aRg.b9 N hcenter
  · exact Or.inr hcap
  · left
    obtain ⟨N, _, _, hx⟩ := H.x2l g9 x hC hpos
    obtain ⟨NT, hxT⟩ := aXs.x61
      (H.edb g9) ((H.aQH g9).symm x)
      (show ∃ N : aBD (H.awp g9) (H.agV g9)
          (2 * H.constant), H.aQH g9
            ((H.aQH g9).symm x) ∈ N.carrier from
        ⟨N, by simpa only [Homeomorph.apply_symm_apply] using hx⟩)
    exact aRg.component NT hxT
  · left
    obtain ⟨N, _, hx⟩ := H.x1C g9
      (hε.trans (min_le_right _ _)) x aeV hpos
    obtain ⟨NT, hxT⟩ := aXs.x62
      (H.edb g9) ((H.aQH g9).symm x)
      (show ∃ N : amn (H.awp g9)
          (anJ * H.epsilon),
          H.aQH g9 ((H.aQH g9).symm x)
            ∈ N.carrier from
        ⟨N, by simpa only [Homeomorph.apply_symm_apply] using hx⟩)
    exact aRg.round NT hxT
end PoincareMT.aho
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set TopologicalSpace
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aaz
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
theorem x0r :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
        [Qg (Qc ℝ (Fin 3)) M] [Qh (𝓡 3) ∞ M]
        [Qf M] [Qk M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} {ε : ℝ} (C : aaz g ε)
        (N : d9 g), ε ≤ ε₀ → N.epsilon ≤ ε₀ →
        N.carrier ⊆ C.aeA → N.IsSeparating →
        ∃ D : Diffeomorph CylModel (𝓡 3) e8 C.aeA ∞,
          range (fun q : aZ => (D (q, 0) : M)) = N.lK := by
  obtain ⟨ε₁, hε₁, cQ, aor⟩ := d9.pSd.{u}
  obtain ⟨ε₂, hε₂, _, sO⟩ := d9.pSe.{u}
  obtain ⟨ε₃, hε₃, _, hchain⟩ := x0s.{u}
  obtain ⟨ε₄, hε₄, _, a6w⟩ := pRH.{u}
  refine ⟨min ε₁ (min ε₂ (min ε₃ ε₄)), lt_min hε₁ (lt_min hε₂ (lt_min hε₃ hε₄)),
    (min_le_left _ _).trans cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g ε C N hε hN hNU ig8
  have hεb : ε ≤ ε₁ ∧ ε ≤ ε₂ ∧ ε ≤ ε₃ ∧ ε ≤ ε₄ := by
    simpa only [le_min_iff] using hε
  have hNb : N.epsilon ≤ ε₁ ∧ N.epsilon ≤ ε₂ ∧ N.epsilon ≤ ε₃ ∧ N.epsilon ≤ ε₄ := by
    simpa only [le_min_iff] using hN
  have fZc := hNU (N.abQ N.aay)
  obtain ⟨⟨i, hi⟩, hcenter⟩ := mem_iUnion.mp fZc
  have hsub (j : ℤ) (hj : j ∈ C.shape.active) : (C.b9 j).carrier ⊆ C.aeA :=
    fun _ hx => mem_iUnion.mpr ⟨⟨j, hj⟩, hx⟩
  let a := ((C.b9 i).dD N.center).2
  have ha : a ∈ Ioo (-(C.b9 i).epsilon⁻¹) (C.b9 i).epsilon⁻¹ :=
    ((C.b9 i).aa3 N.center hcenter).2
  have aRG := aor (C.b9 i) N ((C.aaX i hi).symm ▸ hεb.1)
    (hNb.1.trans cQ) hcenter
  obtain ⟨F, L, hL, hLU, arE, fZd⟩ := sO N (C.b9 i) hNb.2.1
    ((C.aaX i hi).symm ▸ hεb.2.1) ha aRG
  have ec4 : L ⊆ C.aeA := hLU.trans (union_subset hNU (hsub i hi))
  have aeF (j : ℤ) (hj : j ∈ C.shape.active) :
      ∃ (D : Diffeomorph (𝓡 3) (𝓡 3) M M ∞) (K : Set M),
        Qe K ∧ K ⊆ C.aeA ∧ (∀ x, x ∉ K → D x = x) ∧
        D '' (C.b9 j).lK = N.lK := by
    obtain ⟨D, K, hK, hKU, aUU, _, fZe⟩ := hchain C hεb.2.2.1 j hj i hi
    refine ⟨D.trans F, K ∪ L, hK.union hL, union_subset hKU ec4, ?_, ?_⟩
    · intro x hx
      change F (D x) = x
      rw [aUU x (fun h => hx (Or.inl h)), arE x (fun h => hx (Or.inr h))]
    · change (F ∘ D) '' (C.b9 j).lK = N.lK
      rw [image_comp, fZe, fZd]
  have hsep (j : ℤ) (hj : j ∈ C.shape.active) : (C.b9 j).IsSeparating := by
    obtain ⟨D, K, _, hKU, hfix, aaW⟩ := aeF j hj
    have xO : D '' connectedComponent (C.b9 j).center =
        connectedComponent N.center := by
      exact (Homeomorph.l4L D.toHomeomorph
        C.exT.isPreconnected
        (fun x hx => hfix x (fun h => hx (hKU h))) _).trans
          (connectedComponent_eq (C.pSf hj fZc))
    exact ((C.b9 j).dqT N D.toHomeomorph
      xO aaW).mpr ig8
  obtain ⟨D, j, hj, c, hc, asP⟩ := a6w C hεb.2.2.2 hsep
  have hc' : c ∈ Ioo (-(C.b9 j).epsilon⁻¹) (C.b9 j).epsilon⁻¹ := by
    simpa only [C.aaX j hj] using hc
  obtain ⟨G, K₀, hK₀, fn6, atp, _, fZf⟩ :=
    (C.b9 j).fn7 (fun _ => c) contMDiff_const (fun _ => hc')
  obtain ⟨E, K₁, _, l4M, ec5, c1Y⟩ := aeF j hj
  let H := G.symm.trans E
  have auH (x : M) (hx : x ∉ (C.aeA : Set M)) : H x = x := by
    have hG : G x = x := atp x (fun h => hx (hsub j hj (fn6 h)))
    have apS : G.symm x = x := (congrArg G.symm hG).symm.trans (G.symm_apply_apply x)
    change E (G.symm x) = x
    rw [apS, ec5 x (fun h => hx (l4M h))]
  let H₀ := H.izi C.aeA subset_rfl auH
  refine ⟨D.trans H₀, ?_⟩
  change range (fun q : aZ => H (D (q, 0))) = N.lK
  rw [show (fun q : aZ => H (D (q, 0))) =
      H ∘ (fun q : aZ => (D (q, 0) : M)) from rfl, range_comp,
    asP, ← fZf]
  change (E ∘ G.symm) '' (G '' (C.b9 j).lK) = N.lK
  have hcancel : G.symm '' (G '' (C.b9 j).lK) = (C.b9 j).lK :=
    G.toEquiv.symm_image_image _
  rw [image_comp, hcancel, c1Y]
theorem x0t :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
        [Qg (Qc ℝ (Fin 3)) M] [Qh (𝓡 3) ∞ M]
        [Qf M] [Qk M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} {ε : ℝ} (C : aaz g ε)
        (N : d9 g), ε ≤ ε₀ → N.epsilon ≤ ε₀ →
        N.carrier ⊆ C.aeA → N.IsSeparating →
        ∃ Q : ae2 (C.aeA : Set M), Q.asu = N.lK := by
  obtain ⟨ε₀, hε₀, cQ, hnorm⟩ := x0r.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g ε C N hε hN hNU hsep
  obtain ⟨D, hD⟩ := hnorm C N hε hN hNU hsep
  obtain ⟨E, hE⟩ := N.etU
  let q₀ := (N.dD N.center).1
  refine ⟨ae2.dCe C.aeA (E.trans D) q₀, ?_⟩
  rw [ae2.fPw, ← hD]
  congr 1
  funext q
  change (D (E ⟨(q, 1 / 2), mem_univ _, by norm_num⟩) : M) = _
  rw [hE]
end PoincareMT.aaz
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
theorem jOY (n : ℕ) :
    b1b.{u} n := by
  refine { m08 := ?_, m09 := ?_, m10 := ?_ }
  · intro M _ _ _ _ _ _ J F T R hT hR ko kq
    exact jP9 F T R hT hR ko kq
  · intro M _ _ _ _ _ _ J F T R hT hR ko kq L
    exact pvJ F T R hT hR ko kq
      aXQ L
  · intro M _ _ _ _ _ _ _ _ J F T R hT hR ko kq L D
    exact pvK F T R hT hR ko kq L D
theorem ipE (n : ℕ) :
    oN6.{u} n :=
  u5a n aXQ
    etr
    cIH
    jEH
    (jOY 3)
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.nJ
theorem wdL :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 1000 ∧
      ∀ {M : Type u} [Qa M]
        [Qg (Qc ℝ (Fin 3)) M] [Qh (𝓡 3) ∞ M]
        [Qf M] [Qk M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ (C D : nJ g), C.epsilon ≤ ε₀ →
        ∀ (U : Set M) (T : ae2 U),
          C.j9.carrier ⊆ U → Disjoint C.vQ U →
          IsOpen U → (frontier (C.carrier ∪ U)).Nonempty →
          Qe (C.carrier ∪ U ∪ D.carrier) →
          ∃ side : Bool,
            (∃ a ∈ Ioo (0 : ℝ) 1, T.tail side a ⊆ C.carrier) ∧
            ∃ b ∈ Ioo (0 : ℝ) 1, T.tail (!side) b ⊆ D.carrier := by
  obtain ⟨ε₀, hε₀, cQ, bTE⟩ := dTm.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g C D hε U T j6 hdis hU cW hcompact
  have hR : 0 < C.epsilon⁻¹ := inv_pos.mpr C.epsilon_pos
  obtain ⟨hK, hKC, -, aHS, -, cg1⟩ :=
    bTE C hε 0 ⟨neg_neg_of_pos hR, hR⟩
  let K := C.vQ ∪ closure (C.j9.region (-C.epsilon⁻¹) 0)
  let A := C.carrier ∪ U
  let Y := A ∪ D.carrier
  have hAopen : IsOpen A := C.rO.union hU
  have hAc : A = C.vQ ∪ U := by
    rw [show A = C.carrier ∪ U from rfl, C.b1R,
      union_assoc, union_eq_right.mpr j6]
  have dXu : frontier K = C.j9.lK :=
    aHS.trans C.j9.bkT
  let S := (Y \ D.carrier) \ interior K
  have hS : Qe S :=
    (hcompact.diff D.rO).diff isOpen_interior
  have hSU : S ⊆ U := by
    intro x hx
    have hxA : x ∈ A := hx.1.1.resolve_right hx.1.2
    rw [hAc] at hxA
    exact hxA.resolve_left (fun hc => hx.2 (cg1 hc))
  obtain ⟨a, ha, hneg, hpos, abC, agG⟩ :=
    T.cSx
      (hS.union C.j9.ctY)
      (union_subset hSU (C.j9.abQ.trans j6))
  have ha01 : a ∈ Ioo (0 : ℝ) 1 := ⟨ha.1, by linarith [ha.2]⟩
  have hb01 : 1 - a ∈ Ioo (0 : ℝ) 1 := by
    constructor <;> linarith [ha.1, ha.2]
  have kH (V : Set M) (hV : IsPreconnected V)
      (kO : Disjoint V (S ∪ C.j9.lK)) :
      V ⊆ interior K ∨ V ⊆ Kᶜ := by
    apply hV.subset_or_subset isOpen_interior hK.isClosed.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset)
    intro x hx
    by_cases hxK : x ∈ K
    · left
      by_contra hnot
      exact disjoint_left.mp kO hx (Or.inr (dXu ▸
        (show x ∈ frontier K from ⟨subset_closure hxK, hnot⟩)))
    · exact Or.inr hxK
  have abY {V : Set M} (hVU : V ⊆ U)
      (kO : Disjoint V (S ∪ C.j9.lK))
      (hout : V ⊆ Kᶜ) : V ⊆ D.carrier := by
    intro x hx
    by_contra hxD
    have hxS : x ∈ S := ⟨⟨Or.inl (Or.inr (hVU hx)), hxD⟩,
      fun hi => hout hx (interior_subset hi)⟩
    exact disjoint_left.mp kO hx (Or.inl hxS)
  have adto
      (hn : T.tail false a ⊆ interior K)
      (hp : T.tail true (1 - a) ⊆ interior K) : False := by
    have crW : U ⊆ K ∪ T.coordinate '' (univ ×ˢ Icc a (1 - a)) := by
      intro x hx
      by_cases hxt : x ∈ T.tail false a ∪ T.tail true (1 - a)
      · exact Or.inl (hxt.elim (fun h => interior_subset (hn h))
          (fun h => interior_subset (hp h)))
      · exact Or.inr (agG ⟨hx, hxt⟩)
    have hclosure : closure U ⊆ A :=
      (closure_minimal crW (hK.union abC).isClosed).trans
        (union_subset (hKC.trans subset_union_left)
          ((T.eSt ha.1 hb01.2).trans subset_union_right))
    obtain ⟨x, hx⟩ := cW
    have an3 : x ∈ closure A := frontier_subset_closure hx
    rw [hAc, closure_union, C.eSu.closure_eq] at an3
    exact (hAopen.frontier_eq ▸ hx).2
      (an3.elim (fun h => Or.inl (C.a3e h)) (hclosure ·))
  have adtp (hn : T.tail false a ⊆ Kᶜ)
      (hp : T.tail true (1 - a) ⊆ Kᶜ) : False := by
    have crW : K ∩ U ⊆ T.coordinate '' (univ ×ˢ Icc a (1 - a)) := by
      rintro x ⟨hxK, hxU⟩
      apply agG
      exact ⟨hxU, fun h => h.elim (fun h => hn h hxK) (fun h => hp h hxK)⟩
    have hclosure : closure (K ∩ U) ⊆ U :=
      (closure_minimal crW abC.isClosed).trans
        (T.eSt ha.1 hb01.2)
    have fq : C.tZ.center ∈ C.aa4 :=
      C.ar5.symm ▸ C.tZ.aay
    have abH : C.j9.region (-C.epsilon⁻¹) (-C.epsilon⁻¹ / 2) ⊆ K ∩ U := by
      intro x hx
      refine ⟨Or.inr (subset_closure ⟨hx.1, hx.2.1, ?_⟩), j6 hx.1⟩
      linarith [hx.2.2]
    have daZ : C.tZ.center ∈ closure (K ∩ U) :=
      closure_mono abH (C.aUy fq)
    exact disjoint_left.mp hdis (C.boX fq) (hclosure daZ)
  rcases kH (T.tail false a) (T.bJe false ha01).isPreconnected hneg with hn | hn
  · rcases kH (T.tail true (1 - a))
        (T.bJe true hb01).isPreconnected hpos with hp | hp
    · exact (adto hn hp).elim
    · exact ⟨false, ⟨a, ha01, hn.trans (interior_subset.trans hKC)⟩,
        1 - a, hb01, abY (T.tail_subset true hb01) hpos hp⟩
  · rcases kH (T.tail true (1 - a))
        (T.bJe true hb01).isPreconnected hpos with hp | hp
    · exact ⟨true, ⟨1 - a, hb01, hp.trans (interior_subset.trans hKC)⟩,
        a, ha01, abY (T.tail_subset false ha01) hneg hn⟩
    · exact (adtp hn hp).elim
end PoincareMT.nJ
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set TopologicalSpace
open scoped Manifold ContDiff
universe u
namespace PoincareMT.cgx
theorem adsJ :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
        [Qg (Qc ℝ (Fin 3)) M]
        [Qh (𝓡 3) ∞ M] [Qf M] [Qk M]
        [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
        (T : cgx g),
        T.as9.epsilon = T.azi.epsilon →
        T.as9.epsilon = T.iG.epsilon → T.as9.epsilon ≤ ε₀ →
        (∃ x : M, T.carrier = connectedComponent x) →
        ∃ kind : bay,
          Nonempty (aDp kind T.carrier) := by
  obtain ⟨ε₀, hε₀, cQ, b9n⟩ := baL.qGx.{u}
  refine ⟨ε₀, hε₀, cQ.trans (by norm_num), ?_⟩
  intro M _ _ _ _ _ _ _ g T _ _ hε xO
  let U : Opens M := ⟨T.as9.carrier, T.as9.rO⟩
  let V : Opens M := ⟨T.azi.carrier, T.azi.rO⟩
  let W : Opens M := U ⊔ ⟨T.iG.carrier, T.iG.rO⟩
  obtain ⟨_, _, E, _, _⟩ := b9n T.eu1 hε
  have hcompact : Qe ((W : Set M) ∪ V) := T.aCZ_union ▸ T.compact
  have d8E : ∃ x : M, (W : Set M) ∪ V = connectedComponent x :=
    T.aCZ_union ▸ xO
  rw [T.aCZ_union]
  change ∃ kind : bay,
    Nonempty (aDp kind ((W : Set M) ∪ V))
  cases hC : T.as9.aqJ with
  | euclidean =>
    obtain ⟨a, has, hat, ha, hai⟩ := T.as9.g1E hC
    obtain ⟨e, hes, het, he, hei⟩ :=
      dfy.z1R U W E a has hat ha hai
    cases hD : T.azi.aqJ with
    | euclidean =>
      obtain ⟨f, hfs, hft, hf, hfi⟩ := T.azi.g1E hD
      exact ⟨.bFK, dfy.z1P W V e f
        hes het hfs hft he hei hf hfi hcompact d8E⟩
    | bcw =>
      obtain ⟨S⟩ := T.azi.i7w hD
      refine ⟨.boG, ?_⟩
      simpa only [union_comm] using dfy.qB7 V W S
        e hes het he hei (union_comm (W : Set M) V ▸ hcompact)
        (union_comm (W : Set M) V ▸ d8E)
  | bcw =>
    obtain ⟨S⟩ := T.as9.i7w hC
    let S' := dfy.z1S U W E S
    cases hD : T.azi.aqJ with
    | euclidean =>
      obtain ⟨e, hes, het, he, hei⟩ := T.azi.g1E hD
      exact ⟨.boG, dfy.qB7 W V S'
        e hes het he hei hcompact d8E⟩
    | bcw =>
      obtain ⟨SD⟩ := T.azi.i7w hD
      exact dfy.z1T W V S' SD hcompact d8E
end PoincareMT.cgx
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M25
theorem zt5
    (hS : PoincareMT.M25.abJ.ca5)
    (hD : PoincareMT.M25.abJ.cgn) :
    qmZ.{u} := by
  classical
  obtain ⟨rPt, ac8F, ac8G, hCC⟩ :=
    avV.ac7s.{u}
  obtain ⟨nnQ, ac8H, _, hCA⟩ :=
    nJ.ac8I.{u}
  obtain ⟨nnR, ac8J, _, aGp⟩ :=
    ac65.{u}
  obtain ⟨rPu, ac8K, _, ac8L⟩ :=
    ac8M.{u}
  obtain ⟨nnS, ac8N, _, ac8O⟩ :=
    nJ.ac8D.{u}
  refine ⟨min rPt (min nnQ (min nnR (min rPu nnS))),
    lt_min ac8F (lt_min ac8H (lt_min ac8J (lt_min ac8K ac8N))),
    (min_le_left _ _).trans ac8G, ?_⟩
  intro M _ _ _ _ _ _ g H hepsilon x hx hfinite
  have heCC : H.epsilon ≤ rPt := hepsilon.trans (min_le_left _ _)
  have heCA : H.epsilon ≤ nnQ :=
    hepsilon.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ac8R : H.epsilon ≤ nnR :=
    hepsilon.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
  have ac8S : H.epsilon ≤ rPu :=
    hepsilon.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have iCn : H.epsilon ≤ nnS :=
    hepsilon.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  obtain ⟨ac8T, ac8U, ekG, _⟩ := hfinite
  rcases hCC H heCC x hx ⟨ac8T, ac8U, ekG⟩ with z4 | aWX
  · exact z4
  obtain ⟨C0, hC0, _hx0, hno, b, D, _hb, hshape, _hsource, hstart,
    hsep, akf, aG2, _hincidence, K, bVq, i5z, _hKchain,
    diF, bXU, C1, hC1, y, _hyX, aMC, aoF, a3k, nZ, hW⟩ := aWX
  have hW' : H.X ⊆ K.carrier ∪ C1.carrier ∧
      Qe (K.carrier ∪ C1.carrier) ∧ IsClopen (K.carrier ∪ C1.carrier) ∧
      IsConnected (K.carrier ∪ C1.carrier) ∧
      ∃ z : M, K.carrier ∪ C1.carrier = connectedComponent z := hW
  obtain ⟨hXW, biE, _hWclopen, iKg, _hWcomponent⟩ := hW'
  have eFd : C0.epsilon = H.epsilon := H.aPS C0 hC0
  have gfN : C1.epsilon = H.epsilon := H.aPS C1 hC1
  have rPv : C1.epsilon = C0.epsilon := gfN.trans eFd.symm
  have ac8V : C0.epsilon ≤ nnQ := by
    rw [eFd]
    exact heCA
  have ac8W : C0.epsilon ≤ nnR := by
    rw [eFd]
    exact ac8R
  have ac8X : C0.epsilon ≤ nnS := by
    rw [eFd]
    exact iCn
  have dgi : ¬ (C0.carrier \ C0.j9.region
      (C0.epsilon⁻¹ / 2) C0.epsilon⁻¹ ⊆ C1.core) := by
    simpa only [eFd] using hno C1 hC1
  have hout : ∀ i ∈ D.shape.active, 0 < i → (D.b9 i).center ∉ C0.carrier :=
    fun i hi hpos => (akf i hi hpos).2
  have ac8Y : C0.carrier ⊆ K.carrier := by
    simpa only [bVq] using K.dbn
  have halt := hCA C0 C1 ac8V rPv dgi K.carrier
    K.connected.isPreconnected ac8Y y aMC aoF
  dsimp only at halt
  rcases halt with ⟨aTi, hWc, _hWopen, _hWconn, _hWcomp⟩ | hdisjoint
  · have ac8Z : Qe (C0.carrier ∪ C1.carrier) := by
      rw [← aTi]
      exact hWc
    obtain ⟨kind, fo4⟩ :=
      abJ.rPw hS hD
        (abJ.bnP.kwy C0)
        (abJ.bnP.kwy C1) ac8Z
    have xO :
        Nonempty (aDp kind (C0.carrier ∪ C1.carrier)) :=
      fo4
    have an4 : H.X ⊆ C0.carrier ∪ C1.carrier := by
      rw [← aTi]
      exact hXW
    exact PoincareMT.ac7c H C0 C1 kind xO an4
      eFd gfN (H.bFU C0 hC0) (H.bFU C1 hC1)
  · have aAA := aGp C0 C1 D ac8W rPv hshape hstart hsep hout aG2
      dgi K bVq diF hdisjoint y aMC a3k aoF nZ biE
    obtain ⟨Dc, csc, cj8, ac80, rPx⟩ :=
      ac8L H ac8S C0 C1 D hC0 hC1 hshape hstart hsep hout aG2 dgi
        K bVq i5z diF bXU hdisjoint y aMC a3k aoF nZ
        biE iKg aAA
    obtain ⟨dQ, ac81, ac82, ac83, ac84, _hfix, _hfixSymm⟩ :=
      ac8O C0 D hshape ac8X hstart hsep hout
    have ac85 : dQ.source = K.carrier := ac81.trans bXU.symm
    have ac86 : Qi (𝓡 3) (𝓡 3) ∞ dQ K.carrier := by
      rw [bXU]
      exact ac83
    let A0 := abJ.bnP.kwy C0
    let A1 := abJ.bnP.kwy C1
    obtain ⟨B, dmW, _hBepsilon, _hBkind, _hBpuncture⟩ :=
      A0.ac87 K.carrier dQ ac85 ac82 ac86 ac84
    have ac88 : Qe (B.carrier ∪ A1.carrier) := by
      change IsCompact (B.carrier ∪ C1.carrier)
      rw [dmW]
      exact biE
    obtain ⟨kind, nnT⟩ :=
      abJ.rPw hS hD B A1 ac88
    change Nonempty (aDp kind (B.carrier ∪ C1.carrier)) at nnT
    rw [dmW] at nnT
    have xO : Nonempty (aDp kind Dc.carrier) := by
      rw [rPx]
      exact nnT
    have an4 : H.X ⊆ Dc.carrier := by
      rw [rPx]
      exact hXW
    refine PoincareMT.ac7d H Dc kind xO
      an4 ?_ ?_ ac80 ?_ ?_
    · rw [csc]
      exact eFd
    · rw [cj8]
      exact gfN
    · rw [csc]
      exact H.bFU C0 hC0
    · rw [cj8]
      exact H.bFU C1 hC1
end PoincareMT.M25
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem ac8s :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
      [Qg (Qc ℝ (Fin 3)) M]
      [Qh (𝓡 3) ∞ M] [Qf M] [Qk M]
      [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (H : axp g), H.epsilon ≤ oB →
      (∀ N ∈ H.vP, N.bAz) →
      (∃ (C : aaz g H.epsilon) (a b : ℤ),
          C.shape = ae6.finite a b ∧
          H.X ⊆ ⋃ i ∈ C.shape.active, (C.b9 i).carrier) ∨
      (∃ F : bW5 g H.X,
          F.epsilon = H.epsilon ∧ H.X ⊆ F.carrier) := by
  obtain ⟨es, hsp, diu, stop⟩ :=
    axp.ac8f.{u}
  obtain ⟨en, hnp, _, ac8w⟩ :=
    axp.nm3.{u}
  obtain ⟨ep, hpp, _, ac8x⟩ :=
    axp.ac75.{u}
  obtain ⟨er, hrp, _, restart⟩ :=
    axp.ac7e.{u}
  refine ⟨min es (min en (min ep er)), by positivity,
    (min_le_left _ _).trans diu, ?_⟩
  intro M _ _ _ _ _ _ g H he hnon
  classical
  rcases le_min_iff.mp he with ⟨hes, he⟩
  rcases le_min_iff.mp he with ⟨hen, he⟩
  rcases le_min_iff.mp he with ⟨hep, her⟩
  let L : ℝ := H.epsilon⁻¹
  obtain ⟨x, hx⟩ := H.bho.nonempty
  obtain ⟨N, hN, hNx⟩ := H.bCK x hx
  have hNX : N.center ∈ H.X := by rwa [hNx]
  obtain ⟨C, a, b, hshape, _hsource, ha0, hb0, _hstart,
    akf, _hquarters, hinc, hfinal⟩ := stop H hes hnon N hN hNX
  rcases hfinal with hcov | ⟨R, _hR, heR, _hRX, hout, aqe⟩
  · exact Or.inl ⟨C, a, b, hshape, hcov⟩
  have ha : a ∈ C.shape.active := by
    rw [hshape]
    exact ⟨le_rfl, ha0.trans hb0⟩
  have hb : b ∈ C.shape.active := by
    rw [hshape]
    exact ⟨ha0.trans hb0, le_rfl⟩
  have avoid (A : d9 g) (heA : A.epsilon = H.epsilon)
      (hAX : A.center ∈ H.X) (kO : Disjoint H.X (A.region (-L) (-(4 * L / 5)))) :
      (∃ (D : aaz g H.epsilon) (a b : ℤ),
          D.shape = ae6.finite a b ∧
            H.X ⊆ ⋃ i ∈ D.shape.active, (D.b9 i).carrier) ∨
        (∃ F : bW5 g H.X,
          F.epsilon = H.epsilon ∧ H.X ⊆ F.carrier) := by
    rcases restart H her hnon A heA hAX kO with hfinite | ⟨F, heF⟩
    · exact Or.inl hfinite
    · exact Or.inr ⟨F, heF, F.aCA⟩
  rcases aqe with ⟨cW, cGh⟩ | ⟨cW, cGh⟩
  · by_cases kS : ∃ P ∈ H.vP,
        P.center ∈ H.X ∩ (C.b9 a).region (-L) (-(4 * L / 5))
    · obtain ⟨P, hP, hPX⟩ := kS
      obtain ⟨_Q, F, _hQ, heF, _hcarrier⟩ :=
        ac8w H hen C a b hshape R heR cW hout cGh P hP hPX
      exact Or.inr ⟨F, heF, F.aCA⟩
    · apply avoid (C.b9 a) (C.aaX a ha) (akf a ha)
      apply Set.disjoint_left.mpr
      intro y hy wD
      obtain ⟨P, hP, hPy⟩ := H.bCK y hy
      exact kS ⟨P, hP, by simpa only [hPy, mem_inter_iff] using And.intro hy wD⟩
  · by_cases kS : ∃ P ∈ H.vP,
        P.center ∈ H.X ∩ (C.b9 b).region (4 * L / 5) L
    · obtain ⟨P, hP, hPX⟩ := kS
      obtain ⟨_Q, F, _hQ, heF, _hcarrier⟩ :=
        ac8x H hep C a b hshape hinc R heR cW hout cGh P hP hPX
      exact Or.inr ⟨F, heF, F.aCA⟩
    · have kO : Disjoint H.X ((C.b9 b).region (4 * L / 5) L) := by
        apply Set.disjoint_left.mpr
        intro y hy wD
        obtain ⟨P, hP, hPy⟩ := H.bCK y hy
        exact kS ⟨P, hP, by simpa only [hPy, mem_inter_iff] using And.intro hy wD⟩
      apply avoid (C.b9 b).reverse (C.aaX b hb) (akf b hb)
      simpa only [d9.bFP, neg_neg] using kO
end PoincareMT
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY
open dO.Annuli.aqN
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "J" => Icc (0 : ℝ) 1
theorem uY.abvV
    {X ι : Type*} [Qa X]
    {e : ι → Qb X V3} {R D T : Set X} {j : V2 → X}
    (P : uY e R j) (H : Rim ≃ₜ Rim)
    {h : V2 → V2} (dZO : fF h Rim)
    (hh : ∀ z : Rim, (H z : V2) = h z) (side : Bool)
    {y : X} (B : aes e D T y true)
    (hcenter : j (h (aEg side (1 / 2))) = y) :
    ∃ a b : ℝ, 0 < a ∧ a < 1 / 2 ∧ 1 / 2 < b ∧ b < 1 ∧
      e5 e (j ∘ h ∘ aEg side) (Icc a b) ∧
      InjOn (j ∘ h ∘ aEg side) (Icc a b) ∧
      MapsTo (j ∘ h ∘ aEg side) (Icc a b) B.chart.source ∧
      MapsTo (B.chart ∘ (j ∘ h ∘ aEg side)) (Icc a b) B.coordinates.source := by
  have hj : e5 e j Disk :=
    (P.gSy (show (0 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num)).congr
      (fun z hz => P.central z hz)
  have hji : InjOn j Disk := by
    intro z hz w hw heq
    have heq' : P.map (z, 0) = P.map (w, 0) := by
      rw [P.central z hz, P.central w hw]
      exact heq
    exact congrArg Prod.fst (P.injective ⟨hz, by norm_num⟩ ⟨hw, by norm_num⟩ heq')
  have harm (s) (hs : s ∈ J) : aEg side s ∈ Rim :=
    (e3S side ⟨by linarith [hs.1], by linarith [hs.2]⟩).1
  have hmap (s) (hs : s ∈ J) : h (aEg side s) ∈ Disk :=
    sphere_subset_closedBall (hh ⟨_, harm s hs⟩ ▸ (H ⟨_, harm s hs⟩).property)
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ :=
    aa2 (show (0 : ℝ) < 1 by norm_num)
  have hid : fF (id : ℝ → ℝ) J :=
    ⟨K, hK, hKs, K.wY (ContinuousAffineMap.id ℝ ℝ)⟩
  have jU : fF (h ∘ aEg side) J :=
    dZO.comp (ren hid side) harm
  have hp : e5 e (j ∘ h ∘ aEg side) J :=
    hKs ▸ hj.afH K hK (hKs.symm ▸ jU)
      (fun s hs => hmap s (hKs.subset hs))
  have hpi : InjOn (j ∘ h ∘ aEg side) J := by
    intro s hs t ht heq
    have hhst := hji (hmap s hs) (hmap t ht) heq
    have hHst : H ⟨_, harm s hs⟩ = H ⟨_, harm t ht⟩ := by
      apply Subtype.ext
      exact (hh ⟨_, harm s hs⟩).trans (hhst.trans (hh ⟨_, harm t ht⟩).symm)
    have abv8 := congrArg Subtype.val (H.injective hHst)
    have zW := congrArg (cdh side) abv8
    simpa only [iWp side hs, iWp side ht,
      kmb side hs, kmb side ht] using zW
  let O := B.chart.source ∩ B.chart ⁻¹' B.coordinates.source
  have hO : IsOpen O := B.chart.isOpen_inter_preimage B.coordinates.open_source
  have hpoint : (j ∘ h ∘ aEg side) (1 / 2) ∈ O := by
    change j (h (aEg side (1 / 2))) ∈ O
    rw [hcenter]
    exact ⟨B.a3y, B.bnt⟩
  have hcont : ContinuousAt (j ∘ h ∘ aEg side) (1 / 2) :=
    hp.continuousOn.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))
  have hpre : (j ∘ h ∘ aEg side) ⁻¹' O ∈ 𝓝 (1 / 2 : ℝ) :=
    hcont (hO.mem_nhds hpoint)
  obtain ⟨ε, hε, b4e⟩ := Metric.mem_nhds_iff.mp hpre
  let d := min (ε / 2) (1 / 4)
  have hd : 0 < d := lt_min (by positivity) (by norm_num)
  have hds : d ≤ 1 / 4 := min_le_right _ _
  have hdε : d < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  let a := 1 / 2 - d
  let b := 1 / 2 + d
  have hsub : Icc a b ⊆ J := by
    intro s hs
    dsimp [a, b] at hs
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have abp : MapsTo (j ∘ h ∘ aEg side) (Icc a b) O := by
    intro s hs
    apply b4e
    rw [mem_ball, Real.dist_eq, abs_lt]
    dsimp [a, b] at hs
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨L, hL, hLs, _⟩, _⟩, _⟩ :=
    aa2 (show a < b by dsimp [a, b]; linarith)
  refine ⟨a, b, ?_, ?_, ?_, ?_, ?_, hpi.mono hsub,
    fun s hs => (abp hs).1, fun s hs => (abp hs).2⟩
  all_goals try { dsimp [a, b]; linarith }
  exact hLs ▸ hp.restrict_finite L hL (hLs.subset.trans hsub)
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY.dO.Annuli.aqN
open aht.aAr
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "E" => (V2 × ℝ)
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
theorem abwb
    {a b w : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hw : 0 < w) (biW : w ≤ 1 / 2) (side : Bool)
    {q : P2 → E} (hq : fF q (Icc (-w) w ×ˢ Icc a b))
    (hqi : InjOn q (Icc (-w) w ×ˢ Icc a b))
    (aMB : MapsTo q (Icc (-w) w ×ˢ Icc a b) (Rim ×ˢ Ioo (-(1 / 2 : ℝ)) (1 / 2)))
    (hcenter : ∀ s ∈ Icc a b, q (0, s) = (aEg side s, 0))
    (hzero : ∀ p ∈ Icc (-w) w ×ˢ Icc a b, (q p).2 = 0 ↔ p.1 = 0) :
    ∃ (v : ℝ) (g : P2 → P2), 0 < v ∧ v ≤ w ∧ v ≤ 1 / 2 ∧
      fF g (Icc (-v) v ×ˢ Icc a b) ∧
      InjOn g (Icc (-v) v ×ˢ Icc a b) ∧
      MapsTo g (Icc (-v) v ×ˢ Icc a b)
        (Ioo (-(1 / 2 : ℝ)) (3 / 2) ×ˢ Ioo (-(1 / 2 : ℝ)) (1 / 2)) ∧
      (∀ s ∈ Icc a b, g (0, s) = (s, 0)) ∧
      (∀ p ∈ Icc (-v) v ×ˢ Icc a b, (aEg side (g p).1, (g p).2) = q p) ∧
      ∀ p ∈ Icc (-v) v ×ˢ Icc a b, (g p).2 = 0 ↔ p.1 = 0 := by
  have hbase (s : ℝ) (hs : s ∈ Icc a b) : s ∈ Icc (0 : ℝ) 1 :=
    ⟨ha.trans hs.1, hs.2.trans hb⟩
  let f : Icc a b × I → E := fun z => q (w * (z.2 : ℝ), (z.1 : ℝ))
  have hf : Qm f := hq.continuousOn.comp_continuous
    ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).prodMk
      (continuous_subtype_val.comp continuous_fst)) (by
        intro z
        exact ⟨⟨by nlinarith [z.2.property.1], by nlinarith [z.2.property.2]⟩, z.1.property⟩)
  let O : Set E := {z | 0 < sign side * z.1 0}
  have hO : IsOpen O := isOpen_lt continuous_const
    (continuous_const.mul ((continuous_apply 0).comp continuous_fst))
  have mlT (s : Icc a b) : f (s, ⟨0, by norm_num⟩) ∈ O := by
    change 0 < sign side * (q (w * 0, (s : ℝ))).1 0
    rw [mul_zero, hcenter s s.property, iWp side (hbase s s.property)]
    cases side <;> norm_num [a2l, sign]
  let : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨δ, hδ, aqC, aG1⟩ := hf.ciJ hO mlT
  let v := w * δ
  have hv : 0 < v := mul_pos hw hδ
  have hvw : v ≤ w := by dsimp [v]; nlinarith
  have hsub : Icc (-v) v ×ˢ Icc a b ⊆ Icc (-w) w ×ˢ Icc a b := by
    intro p hp
    exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩
  have lC (p : P2) (hp : p ∈ Icc (-v) v ×ˢ Icc a b) : 0 < sign side * (q p).1 0 := by
    have hpa : p.1 / w ∈ Icc (-δ) δ :=
      ⟨(le_div_iff₀ hw).mpr (by dsimp [v] at hp; nlinarith [hp.1.1]),
        (div_le_iff₀ hw).mpr (by dsimp [v] at hp; nlinarith [hp.1.2])⟩
    have hpI : p.1 / w ∈ I := ⟨by linarith [hpa.1], by linarith [hpa.2]⟩
    have h := aG1 ⟨p.2, hp.2⟩ ⟨p.1 / w, hpI⟩ (abs_le.mpr hpa)
    change 0 < sign side * (q (w * (p.1 / w), p.2)).1 0 at h
    simpa [mul_div_cancel₀ _ hw.ne'] using h
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ :=
    (aa2 (by linarith : -v < v)).prod (aa2 hab)
  have hq' : fF q (Icc (-v) v ×ˢ Icc a b) :=
    hKs ▸ hq.restrict K hK (hKs.subset.trans hsub)
  let g : P2 → P2 := fun p => (cdh side (q p).1, (q p).2)
  have hg : fF g (Icc (-v) v ×ˢ Icc a b) :=
    (reo (hq'.postcomp (ContinuousLinearMap.fst ℝ V2 ℝ).toContinuousAffineMap) side).prod_mk
      (hq'.postcomp (ContinuousLinearMap.snd ℝ V2 ℝ).toContinuousAffineMap)
  have wL (p : P2) (hp : p ∈ Icc (-v) v ×ˢ Icc a b) :
      (aEg side (g p).1, (g p).2) = q p :=
    Prod.ext (kma side (aMB (hsub hp)).1 (lC p hp)) rfl
  refine ⟨v, g, hv, hvw, hvw.trans biW, hg, ?_, ?_, ?_, wL, ?_⟩
  · intro p hp z hz heq
    exact hqi (hsub hp) (hsub hz) ((wL p hp).symm.trans
      ((congrArg (fun u : P2 => (aEg side u.1, u.2)) heq).trans (wL z hz)))
  · intro p hp
    exact ⟨m1a side (aMB (hsub hp)).1 (lC p hp), (aMB (hsub hp)).2⟩
  · intro s hs
    dsimp [g]
    rw [hcenter s hs, iWp side (hbase s hs), kmb side (hbase s hs)]
  · intro p hp
    exact hzero p (hsub hp)
end PoincareMT.aY.dO.Annuli.aqN
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
theorem aaWX
    {E ι : Type*} [Qd E] [Qj ℝ E] [FiniteDimensional ℝ E]
    [Finite ι] {A B : ι → Set E}
    (H : ∀ i, (A i ×ˢ I : Set (E × ℝ)) ≃ₜ B i) (hH : ∀ i, (H i).f8)
    (L : C((⋃ i, B i) × I, (⋃ i, B i)))
    (hL : ∀ i (x : B i) (t : I), (L (⟨x,mem_iUnion.mpr ⟨i,x.property⟩⟩,t) : E) =
      aU0 (H i) x t)
    (hpair : ∀ i j (x : E) (hi : x ∈ B i) (hj : x ∈ B j),
      cc4 (H i) ⟨x,hi⟩ = cc4 (H j) ⟨x,hj⟩)
    (τ : (⋃ i, as0 (H i)) ≃ₜ (⋃ i, as0 (H i)))
    (hτ : Function.Involutive τ)
    (bzf : ∀ i (x : A i) (b : Bool),
      (τ (a8m H i x b) : E) = aEG (H i) x (!b))
    (p : (⋃ i, as0 (H i) : Set E)) (hp : τ p ∉ connectedComponent p) :
    ∃ V : (connectedComponentIn (⋃ i, as0 (H i)) (p : E) ×ˢ I : Set (E × ℝ)) ≃ₜ
        connectedComponentIn (⋃ i, B i) (p : E),
      V.f8 ∧
      ∀ z, (V z : E) = bQW H L
        (⟨(z : E × ℝ).1,connectedComponentIn_subset _ _ z.property.1⟩,
          ⟨(z : E × ℝ).2,z.property.2⟩) := by
  classical
  have hA (i : ι) : Qe (A i) := by
    obtain ⟨u,hu,_⟩ := hH i
    have hc := hu.isCompact
    have heq : Prod.fst '' (A i ×ˢ I : Set (E × ℝ)) = A i := by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩; exact hy.1
      · intro hx; exact ⟨(x,0),⟨hx,by norm_num⟩,rfl⟩
    exact heq ▸ hc.image continuous_fst
  obtain ⟨W,dnq,hW⟩ := qYr
    H hA L hL hpair τ hτ bzf
  obtain ⟨V,hV⟩ := aaWR H hH τ hτ W hW p hp
  let Ends := (⋃ i, as0 (H i) : Set E)
  let T := connectedComponentIn Ends (p : E)
  let J : connectedComponent p ≃ₜ T := e09 p
  let V' := (Homeomorph.Set.prod T I).trans
    ((J.symm.prodCongr (Homeomorph.refl I)).trans V)
  have aPL (x : T) : ((J.symm x).val : E) = x := by
    exact congrArg Subtype.val (J.apply_symm_apply x)
  have hV' (z : (T ×ˢ I : Set (E × ℝ))) : (V' z : E) =
      bQW H L
        (⟨(z : E × ℝ).1,connectedComponentIn_subset _ _ z.property.1⟩,
          ⟨(z : E × ℝ).2,z.property.2⟩) := by
    change (V (J.symm ⟨(z : E × ℝ).1,z.property.1⟩,⟨(z : E × ℝ).2,z.property.2⟩) : E) = _
    rw [hV,dnq]
    have hpoint : (J.symm ⟨(z : E × ℝ).1,z.property.1⟩).val =
        (⟨(z : E × ℝ).1,connectedComponentIn_subset _ _ z.property.1⟩ : Ends) :=
      Subtype.ext (aPL ⟨(z : E × ℝ).1,z.property.1⟩)
    rw [hpoint]
  obtain ⟨f,hf,aeh⟩ := aaWl H hH L hL
  obtain ⟨K,hK,hKs⟩ := gTa H hH
  obtain ⟨C,hC,hCs⟩ := mDN K hK (p : E)
  have hCT : C.space = T := by simpa only [hKs] using hCs
  obtain ⟨_,_,_,_,_,_,⟨_,⟨N,hN,hNs,_⟩,_⟩,_⟩ :=
    aa2 (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨M,hM,hMs,_⟩ := C.bwJ N hC hN
  have hMT : M.space = T ×ˢ I := hMs.trans (by rw [hCT,hNs])
  have hMf : fF f (T ×ˢ I) := hMT ▸ hf.restrict M hM
    (hMT.subset.trans (prod_mono (connectedComponentIn_subset Ends (p : E)) subset_rfl))
  refine ⟨V',⟨f,hMf,?_⟩,hV'⟩
  intro z
  exact (hV' z).trans (aeh _ _).symm
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
local notation "Square" => (I ×ˢ I : Set (ℝ × ℝ))
set_option maxHeartbeats 4000000 in
theorem aaU1
    {E X : Type*} [Qd E] [Qj ℝ E]
    [FiniteDimensional ℝ E] [Qn E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (g : E → X) (hgi : InjOn g K.space)
    {S : Set X} (D : ∀ s : K.acf 3, axw K g S s.1)
    (G : ∀ s k, Square ≃ₜ (D s).carrier k)
    (hW : ∀ s k y, (G s k y : E) ∈ (D s).arc ((D s).cap k false) ↔ (y : ℝ × ℝ).2 = 0)
    (hZ : ∀ s k y, (G s k y : E) ∈ (D s).arc ((D s).cap k true) ↔ (y : ℝ × ℝ).2 = 1)
    (hL : ∀ s k b y, (G s k y : E) ∈ (D s).side k b ↔ (y : ℝ × ℝ).1 = if b then 1 else 0)
    (axC : ∀ s k b t, (G s k (ag3 b t) : E) =
      AffineMap.lineMap (G s k (ag3 b 0) : E) (G s k (ag3 b 1) : E) (t : ℝ))
    (F : bgl K g S)
    (i₀ : ∀ j : auL K g S D F.asI F.ball, F.bG4 j.1.1)
    (H : ∀ j : auL K g S D F.asI F.ball,
      (F.cut j.1.1 (i₀ j) ×ˢ I : Set (E × ℝ)) ≃ₜ F.ball j.1.1 j.1.2)
    (flip : ∀ j : auL K g S D F.asI F.ball,
      avy (fun f : ax2 K j.1.1.1 => D f.1) (F.ball j.1.1 j.1.2) → Bool)
    (oA : ∀ j (z : avy (fun f : ax2 K j.1.1.1 => D f.1)
      (F.ball j.1.1 j.1.2)) (u t : I),
      ((H j).symm ⟨G z.1.1.1 z.1.2
        ⟨(u,afQ (flip j z) t),u.property,(afQ (flip j z) t).property⟩,
        z.2 (G _ _ _).property⟩ : E × ℝ) =
        ((G z.1.1.1 z.1.2
          ⟨(u,afQ (flip j z) 0),u.property,(afQ (flip j z) 0).property⟩ : E),(t : ℝ)))
    (C : ∀ j : auL K g S D F.asI F.ball,
      (F.cut j.1.1 (i₀ j) ×ˢ I : Set (E × ℝ)) ≃ₜ akL (H j))
    (hCv : ∀ j x, (C j x : E) = H j (a56 (F.cut j.1.1 (i₀ j)) x))
    (kO : Disjoint (⋃ j, akL (H j)) (g ⁻¹' S))
    (τ : (⋃ j, as0 (C j)) ≃ₜ (⋃ j, as0 (C j)))
    (hτ : Function.Involutive τ)
    (bzf : ∀ j (x : F.cut j.1.1 (i₀ j)) (b : Bool),
      (τ (a8m C j x b) : E) = aEG (C j) x (!b)) :
    ∃ L : C((⋃ j, akL (H j)) × I, (⋃ j, akL (H j))),
      (∀ j (x : akL (H j)) (t : I),
        (L (⟨x,mem_iUnion.mpr ⟨j,x.property⟩⟩,t) : E) = aU0 (C j) x t) ∧
    ∃ W : bUN.Model τ hτ ≃ₜ (⋃ j, akL (H j) : Set E),
      (∀ z, W (bUN.projection τ hτ z) = bQW C L z) ∧
      (∀ p, W (bUN.aCm τ hτ p) = ciS C p) ∧
      (∀ z w, bQW C L z = bQW C L w ↔
        z = w ∨ z = bUN.a0O τ w) := by
  classical
  let : Finite (K.acf 4) := K.bwK hK 4
  let (t : K.acf 4) : Finite (F.asI t) := F.dIw t
  let : Finite (auL K g S D F.asI F.ball) := by
    unfold auL
    infer_instance
  have hagree := mM6 K g hgi D G hW hZ hL axC
    F i₀ H flip oA C hCv kO
  obtain ⟨L,mM7⟩ := mM8 C
    (fun j => (F.dgN j.1.1 (i₀ j)).isCompact) hagree
  have aqI := qYs K g hgi D G hW hZ hL axC
    F i₀ H flip oA C hCv kO
  obtain ⟨W,dVL,mM9⟩ := qYr C
    (fun j => (F.dgN j.1.1 (i₀ j)).isCompact) L mM7 aqI τ hτ bzf
  exact ⟨L,mM7,W,dVL,mM9,mM5 C L mM7 aqI τ bzf⟩
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
local notation "Square" => (I ×ˢ I : Set (ℝ × ℝ))
set_option maxHeartbeats 600000 in
theorem aaVd
    {E X : Type*} [Qd E] [Qj ℝ E]
    [FiniteDimensional ℝ E] [Qn E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (g : E → X) (hgi : InjOn g K.space)
    {S : Set X} (D : ∀ s : K.acf 3, axw K g S s.1)
    (G : ∀ s k, Square ≃ₜ (D s).carrier k)
    (hW : ∀ s k y, (G s k y : E) ∈ (D s).arc ((D s).cap k false) ↔ (y : ℝ × ℝ).2 = 0)
    (hZ : ∀ s k y, (G s k y : E) ∈ (D s).arc ((D s).cap k true) ↔ (y : ℝ × ℝ).2 = 1)
    (hL : ∀ s k b y, (G s k y : E) ∈ (D s).side k b ↔ (y : ℝ × ℝ).1 = if b then 1 else 0)
    (axC : ∀ s k b t, (G s k (ag3 b t) : E) =
      AffineMap.lineMap (G s k (ag3 b 0) : E) (G s k (ag3 b 1) : E) (t : ℝ))
    (F : bgl K g S)
    (i₀ : ∀ j : auL K g S D F.asI F.ball, F.bG4 j.1.1)
    (H : ∀ j : auL K g S D F.asI F.ball,
      (F.cut j.1.1 (i₀ j) ×ˢ I : Set (E × ℝ)) ≃ₜ F.ball j.1.1 j.1.2)
    (hH : ∀ j, (H j).f8)
    (flip : ∀ j : auL K g S D F.asI F.ball,
      avy (fun f : ax2 K j.1.1.1 => D f.1) (F.ball j.1.1 j.1.2) → Bool)
    (oA : ∀ j (z : avy (fun f : ax2 K j.1.1.1 => D f.1)
      (F.ball j.1.1 j.1.2)) (u t : I),
      ((H j).symm ⟨G z.1.1.1 z.1.2
        ⟨(u,afQ (flip j z) t),u.property,(afQ (flip j z) t).property⟩,
        z.2 (G _ _ _).property⟩ : E × ℝ) =
        ((G z.1.1.1 z.1.2
          ⟨(u,afQ (flip j z) 0),u.property,(afQ (flip j z) 0).property⟩ : E),(t : ℝ)))
    (C : ∀ j : auL K g S D F.asI F.ball,
      (F.cut j.1.1 (i₀ j) ×ˢ I : Set (E × ℝ)) ≃ₜ akL (H j))
    (hC : ∀ j, (C j).f8)
    (hCv : ∀ j x, (C j x : E) = H j (a56 (F.cut j.1.1 (i₀ j)) x))
    (kO : Disjoint (⋃ j, akL (H j)) (g ⁻¹' S))
    (δ : ℝ) (hδ : 0 ≤ δ) (kF : δ < 1/2) :
    ∃ r : E → E, fF r (⋃ j, akL (H j)) ∧
      ContinuousOn r (⋃ j, akL (H j)) ∧
      MapsTo r (⋃ j, akL (H j)) K.space ∧
      (∀ j x, r (C j x) = H j (cEs (F.cut j.1.1 (i₀ j)) δ hδ kF x)) ∧
      r '' (⋃ j, akL (H j)) = ⋃ j, aJS (H j) δ := by
  classical
  let Cell := auL K g S D F.asI F.ball
  letI : Finite (K.acf 4) := K.bwK hK 4
  letI (t : K.acf 4) : Finite (F.asI t) := F.dIw t
  letI : Finite Cell := by dsimp [Cell,auL]; infer_instance
  choose Cδ hCδ e1Z using fun j : Cell => aaVe (H j) (hH j) δ hδ kF
  let e (j : Cell) := (C j).symm.trans (Cδ j)
  have he (j : Cell) : (e j).f8 := (hC j).symm.trans (hCδ j)
  have hev (j : Cell) (x : akL (H j)) : (e j x : E) =
      H j (cEs (F.cut j.1.1 (i₀ j)) δ hδ kF ((C j).symm x)) := e1Z j _
  have hagree (j l : Cell) (x : E) (hj : x ∈ akL (H j)) (hl : x ∈ akL (H l)) :
      (e j ⟨x,hj⟩ : E) = e l ⟨x,hl⟩ := by
    rw [hev,hev]
    exact qYB K g hgi D G hW hZ hL axC F i₀ H flip oA
      C hCv kO δ hδ kF j l x hj hl
  let r : E → E := fun x => if hx : x ∈ ⋃ j, akL (H j) then
    e (mem_iUnion.mp hx).choose ⟨x,(mem_iUnion.mp hx).choose_spec⟩ else 0
  have aDn (j : Cell) (x : akL (H j)) : r x = (e j x : E) := by
    have hx : (x : E) ∈ ⋃ j, akL (H j) := mem_iUnion.mpr ⟨j,x.property⟩
    dsimp only [r]
    rw [dif_pos hx]
    exact hagree _ j x _ x.property
  have aYp (j : Cell) : fF r (akL (H j)) := by
    obtain ⟨f,hf,hfv⟩ := he j
    exact hf.congr fun x hx => (hfv ⟨x,hx⟩).symm.trans (aDn j ⟨x,hx⟩).symm
  have qYC := fF.iUnion aYp
  refine ⟨r,qYC,qYC.continuousOn,?_,?_,?_⟩
  · intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    rw [aDn j ⟨x,hj⟩]
    exact K.convexHull_subset_space j.1.1.2.1 (F.b3h j.1.1 j.1.2
      (cEt (H j) δ (e j ⟨x,hj⟩).property))
  · intro j x
    rw [aDn j (C j x),hev,(C j).symm_apply_apply]
  · ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      rw [aDn j ⟨x,hj⟩]
      exact mem_iUnion.mpr ⟨j,(e j ⟨x,hj⟩).property⟩
    · intro hy
      obtain ⟨j,hj⟩ := mem_iUnion.mp hy
      let x := (e j).symm ⟨y,hj⟩
      refine ⟨x,mem_iUnion.mpr ⟨j,x.property⟩,?_⟩
      rw [aDn j x]
      exact congrArg Subtype.val ((e j).apply_symm_apply ⟨y,hj⟩)
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
local notation "Square" => (I ×ˢ I : Set (ℝ × ℝ))
set_option maxHeartbeats 700000 in
theorem aaVS
    {E X : Type*} [Qd E] [Qj ℝ E]
    [FiniteDimensional ℝ E] [Qn E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (g : E → X) (hgi : InjOn g K.space)
    {S : Set X} (D : ∀ s : K.acf 3, axw K g S s.1)
    (G : ∀ s k, Square ≃ₜ (D s).carrier k)
    (hW : ∀ s k y, (G s k y : E) ∈ (D s).arc ((D s).cap k false) ↔ (y : ℝ × ℝ).2 = 0)
    (hZ : ∀ s k y, (G s k y : E) ∈ (D s).arc ((D s).cap k true) ↔ (y : ℝ × ℝ).2 = 1)
    (hL : ∀ s k b y, (G s k y : E) ∈ (D s).side k b ↔ (y : ℝ × ℝ).1 = if b then 1 else 0)
    (axC : ∀ s k b t, (G s k (ag3 b t) : E) =
      AffineMap.lineMap (G s k (ag3 b 0) : E) (G s k (ag3 b 1) : E) (t : ℝ))
    (F : bgl K g S)
    (i₀ : ∀ j : auL K g S D F.asI F.ball, F.bG4 j.1.1)
    (H : ∀ j : auL K g S D F.asI F.ball,
      (F.cut j.1.1 (i₀ j) ×ˢ I : Set (E × ℝ)) ≃ₜ F.ball j.1.1 j.1.2)
    (flip : ∀ j : auL K g S D F.asI F.ball,
      avy (fun f : ax2 K j.1.1.1 => D f.1) (F.ball j.1.1 j.1.2) → Bool)
    (oA : ∀ j (z : avy (fun f : ax2 K j.1.1.1 => D f.1)
      (F.ball j.1.1 j.1.2)) (u t : I),
      ((H j).symm ⟨G z.1.1.1 z.1.2
        ⟨(u,afQ (flip j z) t),u.property,(afQ (flip j z) t).property⟩,
        z.2 (G _ _ _).property⟩ : E × ℝ) =
        ((G z.1.1.1 z.1.2
          ⟨(u,afQ (flip j z) 0),u.property,(afQ (flip j z) 0).property⟩ : E),(t : ℝ)))
    (C : ∀ j : auL K g S D F.asI F.ball,
      (F.cut j.1.1 (i₀ j) ×ˢ I : Set (E × ℝ)) ≃ₜ akL (H j))
    (hC : ∀ j, (C j).f8)
    (hCv : ∀ j x, (C j x : E) = H j (a56 (F.cut j.1.1 (i₀ j)) x))
    (kO : Disjoint (⋃ j, akL (H j)) (g ⁻¹' S))
    (δ : ℝ) (hδ : 0 ≤ δ) (kF : δ < 1/2)
    (Cδ : ∀ j : auL K g S D F.asI F.ball,
      (F.cut j.1.1 (i₀ j) ×ˢ I : Set (E × ℝ)) ≃ₜ aJS (H j) δ)
    (hCδ : ∀ j, (Cδ j).f8)
    (e1Z : ∀ j x, (Cδ j x : E) = H j (cEs (F.cut j.1.1 (i₀ j)) δ hδ kF x))
    (gTh : Disjoint (⋃ j, aJS (H j) δ) (g ⁻¹' S)) :
    ∃ T : (⋃ j, akL (H j)) ≃ₜ (⋃ j, aJS (H j) δ),
      T.f8 ∧ T.symm.f8 ∧
      (∀ j x, (T ⟨C j x,mem_iUnion.mpr ⟨j,(C j x).property⟩⟩ : E) = Cδ j x) ∧
      ∀ x, connectedComponentIn (K.space \ g ⁻¹' S) (T x : E) =
        connectedComponentIn (K.space \ g ⁻¹' S) (x : E) := by
  classical
  let Cell := auL K g S D F.asI F.ball
  letI : Finite (K.acf 4) := K.bwK hK 4
  letI (t : K.acf 4) : Finite (F.asI t) := F.dIw t
  letI : Finite Cell := by dsimp [Cell,auL]; infer_instance
  let e (j : Cell) := (C j).symm.trans (Cδ j)
  have he (j : Cell) : (e j).f8 := (hC j).symm.trans (hCδ j)
  have hev (j : Cell) (x : akL (H j)) : (e j x : E) =
      H j (cEs (F.cut j.1.1 (i₀ j)) δ hδ kF ((C j).symm x)) := e1Z j _
  have hagree (j l : Cell) (x : E) (hj : x ∈ akL (H j)) (hl : x ∈ akL (H l)) :
      (e j ⟨x,hj⟩ : E) = e l ⟨x,hl⟩ := by
    rw [hev,hev]
    exact qYB K g hgi D G hW hZ hL axC F i₀ H flip oA
      C hCv kO δ hδ kF j l x hj hl
  have aaVT (j l : Cell) (x : E)
      (hj : x ∈ aJS (H j) δ) (hl : x ∈ aJS (H l) δ) :
      ((e j).symm ⟨x,hj⟩ : E) = (e l).symm ⟨x,hl⟩ := by
    have hxS : g x ∉ S := fun hs => disjoint_left.mp gTh (mem_iUnion.mpr ⟨j,hj⟩) hs
    have hh := qYj K g hgi D G hW hZ hL axC
      F i₀ H flip oA j l x (cEt (H j) δ hj) (cEt (H l) δ hl)
      hxS ((1/4-δ)/(1-2*δ))
      (mNf (H j) δ hδ kF (Cδ j) (e1Z j) ⟨x,hj⟩)
      (mNf (H l) δ hδ kF (Cδ l) (e1Z l) ⟨x,hl⟩)
    exact (qYG (H j) (C j) (hCv j) δ hδ kF
      (Cδ j) (e1Z j) ⟨x,hj⟩).trans
      (hh.trans (qYG (H l) (C l) (hCv l) δ hδ kF
        (Cδ l) (e1Z l) ⟨x,hl⟩).symm)
  have hover (j l : Cell) (x : akL (H j)) :
      (x : E) ∈ akL (H l) ↔ (e j x : E) ∈ aJS (H l) δ := by
    constructor
    · intro hx
      exact (hagree j l x x.property hx).symm ▸ (e l ⟨x,hx⟩).property
    · intro hx
      have hh := aaVT j l (e j x) (e j x).property hx
      rw [(e j).symm_apply_apply] at hh
      exact hh.symm ▸ ((e l).symm ⟨e j x,hx⟩).property
  obtain ⟨T,hT,hvalue⟩ := Homeomorph.cwF
    (fun j => akL (H j)) (fun j => aJS (H j) δ) e he hover hagree
  refine ⟨T,hT,hT.symm,?_,?_⟩
  · intro j x
    rw [hvalue]
    change (Cδ j ((C j).symm (C j x)) : E) = Cδ j x
    rw [(C j).symm_apply_apply]
  · intro x
    obtain ⟨j,hj⟩ := mem_iUnion.mp x.property
    have hTx : (T x : E) = e j ⟨x,hj⟩ := hvalue j ⟨x,hj⟩
    have hxP : (x : E) ∈ K.space \ g ⁻¹' S :=
      ⟨K.convexHull_subset_space j.1.1.2.1 (F.b3h j.1.1 j.1.2
        (bul (H j) hj)),fun hs => disjoint_left.mp kO x.property hs⟩
    have hyB : (T x : E) ∈ F.ball j.1.1 j.1.2 :=
      hTx ▸ cEt (H j) δ (e j ⟨x,hj⟩).property
    have hyP : (T x : E) ∈ K.space \ g ⁻¹' S :=
      ⟨K.convexHull_subset_space j.1.1.2.1 (F.b3h j.1.1 j.1.2 hyB),
        fun hs => disjoint_left.mp gTh (T x).property hs⟩
    have alR := F.kdY hgi j.1.1 j.1.2 ⟨x,hxP⟩ ⟨T x,hyP⟩
      (bul (H j) hj) hyB
    exact (connectedComponentIn_eq ((Topology.cU7 hxP hyP).mpr alR)).symm
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
def bKg
    {E X : Type*} [Qd E] [Qj ℝ E] [Qn E]
    {K : SimplicialComplex ℝ E} {g : E → X} {S : Set X}
    (D : ∀ s : K.acf 3, axw K g S s.1)
    (F : bgl K g S) (x : E) :=
  {j : auL K g S D F.asI F.ball //
    ((F.ball j.1.1 j.1.2 \ g ⁻¹' S) ∩ connectedComponentIn (K.space \ g ⁻¹' S) x).Nonempty}
set_option maxHeartbeats 600000 in
theorem aaWh
    {E X : Type*} [Qd E] [Qj ℝ E]
    [FiniteDimensional ℝ E] [Qn E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (g : E → X) (hgi : InjOn g K.space)
    {S : Set X} (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 4)
    (D : ∀ s : K.acf 3, axw K g S s.1)
    (F : bgl K g S)
    (bad : Set (ConnectedComponents (K.space \ g ⁻¹' S : Set E)))
    (hbad : ∀ (s : K.acf 3)
      (y : (convexHull ℝ (s.1 : Set E) \ ⋃ i, (D s).arc i : Set E)),
      ConnectedComponents.mk y ∈ (D s).exceptional →
      ConnectedComponents.mk
        (⟨y,(D s).egx s.2.1 hgi y.property⟩ :
          (K.space \ g ⁻¹' S : Set E)) ∈ bad)
    (i₀ : ∀ j : auL K g S D F.asI F.ball, F.bG4 j.1.1)
    (H : ∀ j : auL K g S D F.asI F.ball,
      (F.cut j.1.1 (i₀ j) ×ˢ I : Set (E × ℝ)) ≃ₜ F.ball j.1.1 j.1.2)
    (C : ∀ j : auL K g S D F.asI F.ball,
      (F.cut j.1.1 (i₀ j) ×ˢ I : Set (E × ℝ)) ≃ₜ akL (H j))
    (kO : Disjoint (⋃ j, akL (H j)) (g ⁻¹' S))
    (m : C((⋃ j : auL K g S D F.asI F.ball,
        F.ball j.1.1 j.1.2 \ g ⁻¹' S), (⋃ j, akL (H j))))
    (hm : ∀ j (y : (F.ball j.1.1 j.1.2 \ g ⁻¹' S : Set E)),
      (m ⟨y,mem_iUnion.mpr ⟨j,y.property⟩⟩ : E) = bYO (H j) ⟨y,y.property.1⟩)
    (x : (K.space \ g ⁻¹' S : Set E)) (hx : ConnectedComponents.mk x ∉ bad) :
    Qe (⋃ j : bKg D F (x : E), akL (H j.1)) ∧
    IsConnected (⋃ j : bKg D F (x : E), akL (H j.1)) ∧
    (⋃ j : bKg D F (x : E), akL (H j.1)) ⊆
      connectedComponentIn (K.space \ g ⁻¹' S) (x : E) := by
  classical
  let Cell := auL K g S D F.asI F.ball
  let Index := bKg D F (x : E)
  let P := connectedComponentIn (K.space \ g ⁻¹' S) (x : E)
  let T := ⋃ j : Index, akL (H j.1)
  let U := ⋃ j : Cell, F.ball j.1.1 j.1.2 \ g ⁻¹' S
  letI : Finite (K.acf 4) := K.bwK hK 4
  letI (t : K.acf 4) : Finite (F.asI t) := F.dIw t
  letI : Finite Cell := by dsimp [Cell,auL]; infer_instance
  letI : Finite Index := by dsimp [Index,bKg]; infer_instance
  have hcover : P = ⋃ j : Index, F.ball j.1.1.1 j.1.1.2 \ g ⁻¹' S :=
    qYH K g hgi hpure D F bad hbad x hx
  have lP (j : Index) : F.ball j.1.1.1 j.1.1.2 \ g ⁻¹' S ⊆ P :=
    fun _ hy => hcover.symm.subset (mem_iUnion.mpr ⟨j,hy⟩)
  have gTg (j : Cell) : akL (H j) ⊆ F.ball j.1.1 j.1.2 \ g ⁻¹' S :=
    fun _ hy => ⟨bul (H j) hy,
      fun hS => disjoint_left.mp kO (mem_iUnion.mpr ⟨j,hy⟩) hS⟩
  have hsub : T ⊆ P := iUnion_subset (fun j => (gTg j.1).trans (lP j))
  have hcompact (j : Index) : Qe (akL (H j.1)) := by
    letI : CompactSpace (F.cut j.1.1.1 (i₀ j.1) ×ˢ I : Set (E × ℝ)) :=
      isCompact_iff_compactSpace.mp ((F.dgN j.1.1.1 (i₀ j.1)).isCompact.prod isCompact_Icc)
    letI : CompactSpace (akL (H j.1)) := (C j.1).compactSpace
    exact isCompact_iff_compactSpace.mpr inferInstance
  have hconnected (j : Index) : IsConnected (akL (H j.1)) := by
    exact isConnected_iff_connectedSpace.mpr ((C j.1).symm.connectedSpace_iff.mpr
      (isConnected_iff_connectedSpace.mp
        ((F.dgN j.1.1.1 (i₀ j.1)).isConnected.prod (isConnected_Icc (by norm_num)))))
  have hPU : P ⊆ U := by
    intro y hy
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hcover.subset hy)
    exact mem_iUnion.mpr ⟨j.1,hj⟩
  let f : C(P,E) :=
    ⟨fun y => (m ⟨y,hPU y.property⟩ : E),
      continuous_subtype_val.comp (m.continuous.comp (continuous_subtype_val.subtype_mk _))⟩
  have gMN (j : Index) (y : P) (hy : (y : E) ∈ F.ball j.1.1.1 j.1.1.2) :
      f y = bYO (H j.1) ⟨y,hy⟩ := by
    have hyS := (connectedComponentIn_subset (K.space \ g ⁻¹' S) (x : E) y.property).2
    exact hm j.1 ⟨y,hy,hyS⟩
  let M := range f
  have bNd : IsConnected M := by
    letI : ConnectedSpace P :=
      isConnected_iff_connectedSpace.mp (isConnected_connectedComponentIn_iff.mpr x.property)
    simpa only [image_univ] using isConnected_univ.image f f.continuous.continuousOn
  have hMT : M ⊆ T := by
    rintro _ ⟨y,rfl⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hcover.subset y.property)
    exact mem_iUnion.mpr ⟨j,(gMN j y hj.1).symm ▸ mNk (H j.1) _⟩
  have nZ (j : Index) : (akL (H j.1) ∩ M).Nonempty := by
    obtain ⟨y,hy,hyp⟩ := j.property
    refine ⟨f ⟨y,hyp⟩,?_,⟨⟨y,hyp⟩,rfl⟩⟩
    rw [gMN j ⟨y,hyp⟩ hy.1]
    exact mNk (H j.1) _
  have heq : (⋃ j : Index, akL (H j.1) ∪ M) = T := by
    apply Subset.antisymm
    · exact iUnion_subset (fun j => union_subset
        (show akL (H j.1) ⊆ T from subset_iUnion (fun j : Index => akL (H j.1)) j) hMT)
    · exact iUnion_mono (fun j => subset_union_left)
  have hpre : IsPreconnected T := by
    rw [← heq]
    apply isPreconnected_iUnion
    · obtain ⟨y,hy⟩ := bNd.nonempty
      exact ⟨y,mem_iInter.mpr (fun _ => Or.inr hy)⟩
    · intro j
      exact ((hconnected j).union (nZ j) bNd).isPreconnected
  exact ⟨isCompact_iUnion hcompact,⟨bNd.nonempty.mono hMT,hpre⟩,hsub⟩
theorem aaWi
    {E X : Type*} [Qd E] [Qj ℝ E] [Qn E]
    (K : SimplicialComplex ℝ E) (g : E → X) {S : Set X}
    (D : ∀ s : K.acf 3, axw K g S s.1)
    (F : bgl K g S)
    (i₀ : ∀ j : auL K g S D F.asI F.ball, F.bG4 j.1.1)
    (H : ∀ j : auL K g S D F.asI F.ball,
      (F.cut j.1.1 (i₀ j) ×ˢ I : Set (E × ℝ)) ≃ₜ F.ball j.1.1 j.1.2)
    (kO : Disjoint (⋃ j, akL (H j)) (g ⁻¹' S))
    (x : E)
    (hconn : IsConnected (⋃ j : bKg D F x, akL (H j.1)))
    (hsub : (⋃ j : bKg D F x, akL (H j.1)) ⊆
      connectedComponentIn (K.space \ g ⁻¹' S) x)
    {z : E} (hz : z ∈ ⋃ j : bKg D F x, akL (H j.1)) :
    connectedComponentIn (⋃ j, akL (H j)) z =
      ⋃ j : bKg D F x, akL (H j.1) := by
  have hUP : (⋃ j, akL (H j)) ⊆ K.space \ g ⁻¹' S := by
    intro y hy
    obtain ⟨j,hj⟩ := mem_iUnion.mp hy
    exact ⟨K.convexHull_subset_space j.1.1.2.1
      (F.b3h j.1.1 j.1.2 (bul (H j) hj)),
      fun hS => disjoint_left.mp kO (mem_iUnion.mpr ⟨j,hj⟩) hS⟩
  apply Subset.antisymm
  · intro y hy
    have hyP := connectedComponentIn_mono z hUP hy
    rw [← connectedComponentIn_eq (hsub hz)] at hyP
    have hyU := connectedComponentIn_subset (⋃ j, akL (H j)) z hy
    obtain ⟨j,hj⟩ := mem_iUnion.mp hyU
    have hyS := (hUP (mem_iUnion.mpr ⟨j,hj⟩)).2
    exact mem_iUnion.mpr ⟨⟨j,⟨y,⟨bul (H j) hj,hyS⟩,hyP⟩⟩,hj⟩
  · apply hconn.isPreconnected.subset_connectedComponentIn hz
    exact iUnion_subset (fun j => subset_iUnion (fun j => akL (H j)) j.1)
local notation "Square" => (I ×ˢ I : Set (ℝ × ℝ))
theorem aaVa
    {E X : Type*} [Qd E] [Qj ℝ E]
    [FiniteDimensional ℝ E] [Qn E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (g : E → X) (hgi : InjOn g K.space)
    {S : Set X} (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 4)
    (D : ∀ s : K.acf 3, axw K g S s.1)
    (G : ∀ s k, Square ≃ₜ (D s).carrier k)
    (hW : ∀ s k y, (G s k y : E) ∈ (D s).arc ((D s).cap k false) ↔ (y : ℝ × ℝ).2 = 0)
    (hZ : ∀ s k y, (G s k y : E) ∈ (D s).arc ((D s).cap k true) ↔ (y : ℝ × ℝ).2 = 1)
    (hL : ∀ s k b y, (G s k y : E) ∈ (D s).side k b ↔ (y : ℝ × ℝ).1 = if b then 1 else 0)
    (axC : ∀ s k b t, (G s k (ag3 b t) : E) =
      AffineMap.lineMap (G s k (ag3 b 0) : E) (G s k (ag3 b 1) : E) (t : ℝ))
    (F : bgl K g S)
    (bad : Set (ConnectedComponents (K.space \ g ⁻¹' S : Set E)))
    (hbad : ∀ (s : K.acf 3)
      (y : (convexHull ℝ (s.1 : Set E) \ ⋃ i, (D s).arc i : Set E)),
      ConnectedComponents.mk y ∈ (D s).exceptional →
      ConnectedComponents.mk
        (⟨y,(D s).egx s.2.1 hgi y.property⟩ :
          (K.space \ g ⁻¹' S : Set E)) ∈ bad)
    (i₀ : ∀ j : auL K g S D F.asI F.ball, F.bG4 j.1.1)
    (H : ∀ j : auL K g S D F.asI F.ball,
      (F.cut j.1.1 (i₀ j) ×ˢ I : Set (E × ℝ)) ≃ₜ F.ball j.1.1 j.1.2)
    (flip : ∀ j : auL K g S D F.asI F.ball,
      avy (fun f : ax2 K j.1.1.1 => D f.1) (F.ball j.1.1 j.1.2) → Bool)
    (oA : ∀ j (z : avy (fun f : ax2 K j.1.1.1 => D f.1)
      (F.ball j.1.1 j.1.2)) (u t : I),
      ((H j).symm ⟨G z.1.1.1 z.1.2
        ⟨(u,afQ (flip j z) t),u.property,(afQ (flip j z) t).property⟩,
        z.2 (G _ _ _).property⟩ : E × ℝ) =
        ((G z.1.1.1 z.1.2
          ⟨(u,afQ (flip j z) 0),u.property,(afQ (flip j z) 0).property⟩ : E),(t : ℝ)))
    (C : ∀ j : auL K g S D F.asI F.ball,
      (F.cut j.1.1 (i₀ j) ×ˢ I : Set (E × ℝ)) ≃ₜ akL (H j))
    (kO : Disjoint (⋃ j, akL (H j)) (g ⁻¹' S))
    (x : (K.space \ g ⁻¹' S : Set E)) (hx : ConnectedComponents.mk x ∉ bad) :
    Qe (⋃ j : bKg D F (x : E), akL (H j.1)) ∧
    IsConnected (⋃ j : bKg D F (x : E), akL (H j.1)) ∧
    (⋃ j : bKg D F (x : E), akL (H j.1)) ⊆
      connectedComponentIn (K.space \ g ⁻¹' S) (x : E) ∧
    ∀ z ∈ (⋃ j : bKg D F (x : E), akL (H j.1)),
      connectedComponentIn (⋃ j, akL (H j)) z =
        ⋃ j : bKg D F (x : E), akL (H j.1) := by
  obtain ⟨m,hm⟩ := aaWj K hK g hgi D G hW hZ hL axC
    F i₀ H flip oA
  obtain ⟨hcompact,hconn,hsub⟩ := aaWh K hK g hgi hpure
    D F bad hbad i₀ H C kO m hm x hx
  exact ⟨hcompact,hconn,hsub,fun _ hz =>
    aaWi K g D F i₀ H kO x hconn hsub hz⟩
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Filter
open scoped Topology
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
theorem aaVE
    {E ι L : Type*} [Qa E] [T2Space E] [Zero E] [Finite ι]
    [Qa L] [LocallyPathConnectedSpace L]
    {A B : ι → Set E} {S : Set E}
    (H : ∀ j, (A j ×ˢ I : Set (E × ℝ)) ≃ₜ B j)
    (C : ∀ j, (A j ×ˢ I : Set (E × ℝ)) ≃ₜ akL (H j))
    (hA : ∀ j, Qe (A j))
    (r : E → E) (hr : ContinuousOn r (⋃ j, akL (H j)))
    (hrv : ∀ j x, r (C j x) = H j x)
    (R : ((⋃ j, akL (H j)) \ ⋃ j, as0 (C j) : Set E) ≃ₜ
      ((⋃ j, B j) \ S : Set E)) (hR : ∀ x, (R x : E) = r x)
    (φ : C(L × ℝ,E)) {ε : ℝ} (hε : 0 < ε)
    (hzero : ∀ a, φ (a,0) ∈ S)
    (az2 : ∀ a t, t ∈ Ioo 0 ε → φ (a,t) ∈ (⋃ j, B j) \ S) :
    ∃ (σ : C(L,(⋃ j, as0 (C j)))) (η : L × ℝ → (⋃ j, akL (H j))),
      (∀ a, r (σ a) = φ (a,0)) ∧
      (∀ a, Tendsto η (𝓝 a ×ˢ 𝓝[>] 0) (𝓝 (ciS C (σ a)))) ∧
      ∀ a t, t ∈ Ioo 0 ε → (η (a,t) : E) ∉ ⋃ j, as0 (C j) ∧
        r (η (a,t)) = φ (a,t) := by
  let U := ⋃ j, akL (H j)
  let Q := ⋃ j, as0 (C j)
  have hcompact (j) : Qe (akL (H j)) := by
    let : CompactSpace (A j ×ˢ I : Set (E × ℝ)) :=
      isCompact_iff_compactSpace.mp ((hA j).prod isCompact_Icc)
    let : CompactSpace (akL (H j)) := (C j).compactSpace
    exact isCompact_iff_compactSpace.mpr inferInstance
  let : CompactSpace U := isCompact_iff_compactSpace.mp (isCompact_iUnion hcompact)
  let f : U → E := fun x => r x
  let D : Set U := {x | (x : E) ∉ Q}
  let flatten : D ≃ₜ (U \ Q : Set E) :=
    { toFun := fun x => ⟨x.1.1,x.1.2,x.2⟩
      invFun := fun x => ⟨⟨x.1,x.2.1⟩,x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  let R' := flatten.trans R
  have hR' (x : D) : f x = (R' x : E) := (hR (flatten x)).symm
  have hfinite (a : L) : (f ⁻¹' {φ (a,0)}).Finite := by
    refine (kgu H C r hrv (φ (a,0))).1.of_injOn ?_
      Subtype.val_injective.injOn
    exact fun x hx => ⟨x.property,hx⟩
  obtain ⟨σ,η,hσ,hlim,hη,_⟩ := qYU
    hr.domRestrict R' hR' φ hε az2 hfinite
  change ∀ a, r (σ a) = φ (a,0) at hσ
  have hσQ (a : L) : (σ a : E) ∈ Q := by
    by_contra ha
    have hnot := (R' ⟨σ a,ha⟩).property.2
    rw [← hR'] at hnot
    change r (σ a) ∉ S at hnot
    rw [hσ a] at hnot
    exact hnot (hzero a)
  let σ' : C(L,Q) := ⟨fun a => ⟨σ a,hσQ a⟩,
    (continuous_subtype_val.comp σ.continuous).subtype_mk _⟩
  refine ⟨σ',η,hσ,hlim,?_⟩
  intro a t ht
  rw [hη a t ht]
  refine ⟨(R'.symm ⟨φ (a,t),az2 a t ht⟩).property,?_⟩
  change f (R'.symm ⟨φ (a,t),az2 a t ht⟩) = φ (a,t)
  rw [hR',R'.apply_symm_apply]
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
local notation "Square" => (I ×ˢ I : Set (ℝ × ℝ))
theorem qYl
    {E : Type*} [Qa E] {A B : Set E}
    (H : (A ×ˢ I : Set (E × ℝ)) ≃ₜ B) (y : A ×ˢ I) :
    (H y : E) ∈ as0 H ↔ (y : E × ℝ).2 = 0 ∨ (y : E × ℝ).2 = 1 := by
  constructor
  · rintro ⟨⟨a,b⟩,h⟩
    have he := H.injective (Subtype.ext h)
    have ht := congrArg (fun z : A ×ˢ I => (z : E × ℝ).2) he
    cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at ht
    · exact Or.inl ht.symm
    · exact Or.inr ht.symm
  · rintro (h | h)
    · refine ⟨(⟨(y : E × ℝ).1,y.property.1⟩,false),?_⟩
      apply congrArg (fun z => (H z : E))
      exact Subtype.ext (Prod.ext rfl h.symm)
    · refine ⟨(⟨(y : E × ℝ).1,y.property.1⟩,true),?_⟩
      apply congrArg (fun z => (H z : E))
      exact Subtype.ext (Prod.ext rfl h.symm)
theorem mM3
    {E ι : Type*} [Qa E] (A B T : ι → Set E) (S : Set E)
    (H : ∀j, (A j ×ˢ I : Set (E × ℝ)) ≃ₜ B j)
    (C : ∀j, (A j ×ˢ I : Set (E × ℝ)) ≃ₜ T j)
    (hcap : ∀j y, (H j y : E) ∈ S ↔ (y : E × ℝ).2 = 0 ∨ (y : E × ℝ).2 = 1)
    (r : E → E) (hr : ∀j y, r (C j y) = H j y)
    {x : E} (hx : x ∈ ⋃j,T j) :
    r x ∈ S ↔ x ∈ ⋃j,as0 (C j) := by
  constructor
  · intro hs
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    let y := (C j).symm ⟨x,hj⟩
    have hv : (C j y : E) = x := congrArg Subtype.val ((C j).apply_symm_apply _)
    have ht : (y : E × ℝ).2 = 0 ∨ (y : E × ℝ).2 = 1 :=
      (hcap j y).mp (by rw [← hr, hv]; exact hs)
    exact mem_iUnion.mpr ⟨j,hv ▸ (qYl (C j) y).mpr ht⟩
  · intro he
    obtain ⟨j,⟨⟨a,b⟩,rfl⟩⟩ := mem_iUnion.mp he
    unfold aEG
    rw [hr,hcap]
    cases b <;> simp
theorem mM4
    {E : Type*} [Qa E] {A B : Set E}
    (H : (A ×ˢ I : Set (E × ℝ)) ≃ₜ B) (y : B) :
    bD6 (1/4) (H.symm y : E × ℝ).2 ∈ I := by
  have ht := (H.symm y).property.2
  unfold bD6
  constructor <;> linarith [ht.1,ht.2]
theorem qYm
    {E : Type*} [Qa E] {A B : Set E}
    (H : (A ×ˢ I : Set (E × ℝ)) ≃ₜ B)
    (C : (A ×ˢ I : Set (E × ℝ)) ≃ₜ akL H)
    (hCv : ∀ x, (C x : E) = H (a56 A x)) (y : B) :
    (C (H.symm y) : E) =
      dYw H y (1/4) (mM4 H y) := by
  rw [hCv]
  change (H _ : E) = H _
  congr 2
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · change 1/4+(H.symm y : E × ℝ).2/2 =
      (1-1/4)*(H.symm y : E × ℝ).2+(1/4)*(1-(H.symm y : E × ℝ).2)
    ring
set_option maxHeartbeats 600000 in
theorem aaUV
    {E X : Type*} [Qd E] [Qj ℝ E]
    [FiniteDimensional ℝ E] [Qn E]
    (K : SimplicialComplex ℝ E) (g : E → X) (hgi : InjOn g K.space)
    {S : Set X} (D : ∀ s : K.acf 3, axw K g S s.1)
    (G : ∀ s k, Square ≃ₜ (D s).carrier k)
    (hW : ∀ s k y, (G s k y : E) ∈ (D s).arc ((D s).cap k false) ↔ (y : ℝ × ℝ).2 = 0)
    (hZ : ∀ s k y, (G s k y : E) ∈ (D s).arc ((D s).cap k true) ↔ (y : ℝ × ℝ).2 = 1)
    (hL : ∀ s k b y, (G s k y : E) ∈ (D s).side k b ↔ (y : ℝ × ℝ).1 = if b then 1 else 0)
    (axC : ∀ s k b t, (G s k (ag3 b t) : E) =
      AffineMap.lineMap (G s k (ag3 b 0) : E) (G s k (ag3 b 1) : E) (t : ℝ))
    (F : bgl K g S)
    (i₀ : ∀ j : auL K g S D F.asI F.ball, F.bG4 j.1.1)
    (H : ∀ j : auL K g S D F.asI F.ball,
      (F.cut j.1.1 (i₀ j) ×ˢ I : Set (E × ℝ)) ≃ₜ F.ball j.1.1 j.1.2)
    (flip : ∀ j : auL K g S D F.asI F.ball,
      avy (fun f : ax2 K j.1.1.1 => D f.1) (F.ball j.1.1 j.1.2) → Bool)
    (oA : ∀ j (z : avy (fun f : ax2 K j.1.1.1 => D f.1)
      (F.ball j.1.1 j.1.2)) (u t : I),
      ((H j).symm ⟨G z.1.1.1 z.1.2
        ⟨(u,afQ (flip j z) t),u.property,(afQ (flip j z) t).property⟩,
        z.2 (G _ _ _).property⟩ : E × ℝ) =
        ((G z.1.1.1 z.1.2
          ⟨(u,afQ (flip j z) 0),u.property,(afQ (flip j z) 0).property⟩ : E),(t : ℝ)))
    (C : ∀ j : auL K g S D F.asI F.ball,
      (F.cut j.1.1 (i₀ j) ×ˢ I : Set (E × ℝ)) ≃ₜ akL (H j))
    (hCv : ∀ j x, (C j x : E) = H j (a56 (F.cut j.1.1 (i₀ j)) x))
    (r : E → E) (hr : ∀ j x, r (C j x) = H j x) :
    InjOn r ((⋃ j, akL (H j)) \ r ⁻¹' (g ⁻¹' S)) := by
  intro x hx y hy hxy
  obtain ⟨j,hj⟩ := mem_iUnion.mp hx.1
  obtain ⟨l,hl⟩ := mem_iUnion.mp hy.1
  let sx := (C j).symm ⟨x,hj⟩
  let sy := (C l).symm ⟨y,hl⟩
  have hrx : r x = H j sx := by simpa only [sx,(C j).apply_symm_apply] using hr j sx
  have hry : r y = H l sy := by simpa only [sy,(C l).apply_symm_apply] using hr l sy
  have hzj : r x ∈ F.ball j.1.1 j.1.2 := hrx ▸ (H j sx).property
  have hzl : r x ∈ F.ball l.1.1 l.1.2 := (hxy.trans hry) ▸ (H l sy).property
  have aaUW : (C j ((H j).symm ⟨r x,hzj⟩) : E) = x := by
    have he : (⟨r x,hzj⟩ : F.ball j.1.1 j.1.2) = H j sx := Subtype.ext hrx
    rw [he,(H j).symm_apply_apply]
    exact congrArg Subtype.val ((C j).apply_symm_apply ⟨x,hj⟩)
  have aaUX : (C l ((H l).symm ⟨r x,hzl⟩) : E) = y := by
    have he : (⟨r x,hzl⟩ : F.ball l.1.1 l.1.2) = H l sy := Subtype.ext (hxy.trans hry)
    rw [he,(H l).symm_apply_apply]
    exact congrArg Subtype.val ((C l).apply_symm_apply ⟨y,hl⟩)
  have hh := qYj K g hgi D G hW hZ hL axC
    F i₀ H flip oA j l (r x) hzj hzl hx.2 (1/4)
    (mM4 (H j) ⟨r x,hzj⟩)
    (mM4 (H l) ⟨r x,hzl⟩)
  exact aaUW.symm.trans ((qYm (H j) (C j) (hCv j) _).trans
    (hh.trans ((qYm (H l) (C l) (hCv l) _).symm.trans aaUX)))
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
theorem kpW.ab3J
    {ι κ : Type*} {e : ι → OpenPartialHomeomorph X0 V3}
    {d : κ → OpenPartialHomeomorph X0 V3}
    {phi oF : C(H0, H0)} {R : Set X0} {a b : ℝ}
    (h : kpW e d phi R oF a b)
    (heR : j3 e R)
    (a2j : ∀ x : R, Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(R, X0)) x))
    (ha : 0 < a) (hab : a < b) (hb : b < p)
    (hreg : ∀ theta ∈ ({a, b} : Set ℝ), bVg e R phi (theta : C0))
    {cut alpha beta aZj u v : ℝ}
    (aal : cut < alpha) (aam : beta < cut + p)
    (hu : aZj < u) (hv : v < aZj + p)
    (fO : R ⊆ rG phi ⁻¹' AddCircle.nV p alpha beta)
    (kJ : R ⊆ wM phi ⁻¹' AddCircle.nV p u v) :
    ∀ side : Bool,
      let N := R ∩ aau oF ⁻¹'
        AddCircle.nV p (if side then b else a) (if side then a + p else b)
      ∀ x : N, Subsingleton (FundamentalGroup N x) := by
  obtain ⟨psi, A, hA, hAR, nT, daj, d6X, _, _, ⟨auY⟩, _, terminal, heq⟩ := h
  have fq : (frontier R ∩ aau phi ⁻¹' {(a : C0)}).Nonempty := by
    obtain ⟨x, hx, zW⟩ := terminal.boundary a
    refine ⟨x, hx, ?_⟩
    change aau phi x = (a : C0)
    have hxA : x ∉ A := fun h => hx.2 (hAR h)
    rw [bBy, ← nT x hxA,
      ← bBy]
    exact zW
  have gYi : R ⊆ rG psi ⁻¹' AddCircle.nV p alpha beta := by
    rw [daj]
    exact fO
  have gYj : R ⊆ wM psi ⁻¹' AddCircle.nV p u v := by
    rw [d6X]
    exact kJ
  have bUb := ab3K e phi psi auY
    heR a2j hA hAR nT ha hab hb hreg terminal.geometry fq
    aal aam hu hv gYi gYj
  have aKF (T : Set C0) :
      R ∩ aau oF ⁻¹' T = R ∩ aau psi ⁻¹' T := by
    ext x
    by_cases hx : x ∈ R
    · have apq : aau oF x = aau psi x := by
        rw [bBy, heq hx, ← bBy]
      simp only [mem_inter_iff, mem_preimage, apq]
    · simp only [mem_inter_iff, hx, false_and]
  intro side
  dsimp only
  rw [aKF]
  exact bUb side
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set
namespace PoincareMT.aY
open acr
local notation "V3" => (Fin 3 → ℝ)
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "B" => agD (Fin 1) (Fin 2) L
local notation "p" => (4 * (128 : ℝ))
theorem abUz
    {α β : Type*} {e : α → Qb X V3}
    {d : β → Qb X V3}
    (hI : alo e R) (hd : aex (Fin 1) (Fin 2) L d)
    (phi : C(H, H))
    (jw : aa8 e d (acD (Fin 1) (Fin 2) L phi))
    (F : (ContinuousMap.id H).HomotopyRel phi B) :
    ∃ g : H ≃ₜ H,
      bbz e d (bjS (Fin 1) (Fin 2) L g) ∧
      Nonempty (phi.HomotopyRel ⟨g, g.continuous⟩ B) ∧
      Nonempty ((ContinuousMap.id H).HomotopyRel ⟨g, g.continuous⟩ B) := by
  obtain ⟨M, hm⟩ := abUA e d hd phi jw hI F
  obtain ⟨m₀⟩ := hm (M.a, M.b) (by simp)
  obtain ⟨m₁⟩ := hm (M.b, M.a + p) (by simp)
  obtain ⟨S₀, S₁, E, hE₀, hE₁, hfix⟩ :=
    abUB hd m₀ m₁
  have hE : aa8 d e ⟨E, E.continuous⟩ := by
    apply abUC hd hI.1 ⟨E, E.continuous⟩
      (show 0 < M.a by linarith [M.gcJ.1])
      (show M.a < M.b by linarith [M.gcJ.2, M.gcK.1])
      (show M.b < p by linarith [M.gcK.2])
    intro uv huv K hK q hq hmap
    rcases huv with rfl | rfl
    · exact S₀.rnp hd ⟨E, E.continuous⟩
        hE₀ K hK q hq hmap
    · exact S₁.rnp hd ⟨E, E.continuous⟩
        hE₁ K hK q hq hmap
  let Q := aoO (Fin 1) (Fin 2) L
  let g : H ≃ₜ H := Q.symm.trans (E.trans Q)
  have hg : bjS (Fin 1) (Fin 2) L g = E := by
    apply Homeomorph.ext
    intro x
    change Q.symm (Q (E (Q.symm (Q x)))) = E x
    rw [Q.symm_apply_apply, Q.symm_apply_apply]
  have fq (x : H) (hx : x ∈ B) : g x = x := by
    have hx' : (Q.symm x : X) ∈ frontier R := by
      have hb := Set.ext_iff.mp (eja
        (Fin 1) (Fin 2) L) (Q.symm x)
      apply hb.mp
      change Q (Q.symm x) ∈ B
      simpa only [Q.apply_symm_apply] using hx
    change Q (E (Q.symm x)) = x
    rw [hfix _ hx', Q.apply_symm_apply]
  apply abUD hd g ?_ fq phi F
  simpa only [hg] using hE
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology wZ
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Ann" => m9 8 1
theorem acvf
    {X ι : Type*} [MetricSpace X]
    {e : ι → Qb X V3} {R W : Set X} (he : j3 e R)
    {f g : P2 → X}
    (hf : e5 e f Ann) (hg : e5 e g Ann)
    (hfi : InjOn f Ann) (hgi : InjOn g Ann) (hfR : MapsTo f Ann R) (hgR : MapsTo g Ann R)
    (hfp : ∀ x ∈ Ann, f x ∈ frontier R ↔ x ∈ frontier Ann)
    (hgp : ∀ x ∈ Ann, g x ∈ frontier R ↔ x ∈ frontier Ann)
    (fq : ∀ x ∈ Ann ∩ frontier Ann, f x ∈ g '' Ann →
      ∃ B : aes e (g '' Ann) (f '' Ann) (f x) true,
        (∀ z ∈ B.coordinates.source, B.chart.symm z ∈ R ↔ 0 ≤ (B.coordinates z).1.2) ∧
        ∀ z ∈ B.coordinates.source, B.chart.symm z ∈ frontier R ↔ (B.coordinates z).1.2 = 0)
    (hinterior : ∀ x ∈ Ann \ frontier Ann, f x ∈ g '' Ann →
      Nonempty (aes e (g '' Ann) (f '' Ann) (f x) false))
    (hball : c8 ℝ (Ann ∩ g ⁻¹' (f '' Ann))
      ((Ann ∩ g ⁻¹' (f '' Ann)) ∩ frontier Ann))
    (hW : IsOpen W) (hCW : f '' Ann ∩ g '' Ann ⊆ W) :
    Nonempty (af0 e R W Ann Ann
      (Ann ∩ g ⁻¹' (f '' Ann)) (Ann ∩ f ⁻¹' (g '' Ann)) g f) := by
  have hb : ∀ y ∈ Ann, g y ∈ f '' Ann → g y ∈ frontier R →
      ∃ B : aes e (g '' Ann) (f '' Ann) (g y) true,
        (∀ z ∈ B.coordinates.source, B.chart.symm z ∈ R ↔ 0 ≤ (B.coordinates z).1.2) ∧
        ∀ z ∈ B.coordinates.source, B.chart.symm z ∈ frontier R ↔ (B.coordinates z).1.2 = 0 := by
    intro y hy hxy auv
    obtain ⟨x, hx, hxy⟩ := hxy
    obtain ⟨B, hBR, hBF⟩ := fq x ⟨hx, (hfp x hx).mp (hxy.symm ▸ auv)⟩
      ⟨y, hy, hxy.symm⟩
    exact hxy ▸ ⟨B, hBR, hBF⟩
  have hi : ∀ y ∈ Ann, g y ∈ f '' Ann → g y ∈ interior R →
      Nonempty (aes e (g '' Ann) (f '' Ann) (g y) false) := by
    intro y hy hxy aB5
    obtain ⟨x, hx, hxy⟩ := hxy
    have ag8 : x ∉ frontier Ann := fun hh ↦
      ((hfp x hx).mpr hh).2 (hxy.symm ▸ aB5)
    exact hxy ▸ hinterior x ⟨hx, ag8⟩ ⟨y, hy, hxy.symm⟩
  have himage : g '' (Ann ∩ g ⁻¹' (f '' Ann)) = f '' (Ann ∩ f ⁻¹' (g '' Ann)) := by
    ext z
    constructor
    · rintro ⟨y, ⟨hy, x, hx, hxy⟩, rfl⟩
      exact ⟨x, ⟨hx, y, hy, hxy.symm⟩, hxy⟩
    · rintro ⟨x, ⟨hx, y, hy, hyx⟩, rfl⟩
      exact ⟨y, ⟨hy, x, hx, hyx.symm⟩, hyx⟩
  have hQ : frontier Ann ⊆ Ann := dJr.isClosed.frontier_subset
  obtain ⟨J, hJ, hJs⟩ := duB
  have akj := mKH he J J hJ hJ g f
    (hJs.symm ▸ hg) (hJs.symm ▸ hf) (hJs.symm ▸ hgi) (hJs.symm ▸ hfi)
    (hJs.symm ▸ hgR) (hJs.symm ▸ hfR) (frontier Ann) (frontier Ann)
    (hJs.symm ▸ hQ) (hJs.symm ▸ hQ) (hJs.symm ▸ hgp) (hJs.symm ▸ hfp)
    (hJs.symm ▸ hb) (hJs.symm ▸ hi)
    (Ann ∩ g ⁻¹' (f '' Ann)) (Ann ∩ f ⁻¹' (g '' Ann))
    (hJs.symm ▸ inter_subset_left) (hJs.symm ▸ inter_subset_left) hball himage
    (by rw [hJs, sdiff_self]; exact isClosed_empty) hW
    (fun z hz ↦ by
      obtain ⟨y, hy, rfl⟩ := hz
      exact hCW ⟨hy.2, y, hy.1, rfl⟩)
  rw [hJs] at akj
  exact akj
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli.bsa
open aht aht.aAr aqN aef
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (0 : ℝ) 1
local notation "J" => Icc (-1 : ℝ) 1
local notation "Rect" => (I ×ˢ I : Set P2)
theorem krW (s : ℝ) :
    cM6 '' ({s} ×ˢ I) = {1-s} ×ˢ I := by
  ext z
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨by change 1-p.1 = 1-s; rw [hp.1],hp.2⟩
  · rintro ⟨hs,ht⟩
    exact ⟨(s,z.2),⟨rfl,ht⟩,Prod.ext hs.symm rfl⟩
theorem rzu {X : Type*} (f g : P2 → X) {s t : ℝ}
    (h : ∀ u ∈ I, f (s,u) = g (t,u)) :
    f '' ({s} ×ˢ I) = g '' ({t} ×ˢ I) := by
  ext y
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨(t,p.2),⟨rfl,hp.2⟩,(h p.2 hp.2).symm.trans (congrArg f (Prod.ext hp.1.symm rfl))⟩
  · rintro ⟨p,hp,rfl⟩
    exact ⟨(s,p.2),⟨rfl,hp.2⟩,(h p.2 hp.2).trans (congrArg g (Prod.ext hp.1.symm rfl))⟩
variable {X ι : Type*} [Qa X] [T2Space X]
  {e : ι → Qb X V3} {R W : Set X}
  {S T C D : Set P2} {f₀ f₁ : P2 → X}
set_option maxHeartbeats 1600000 in
theorem ryx
    (U : af0 e R W S T C D f₀ f₁)
    (hR : Qe R) (he : j3 e R)
    {r w : ℝ} (hw : 0 < w) (hr1 : r ≤ 1)
    {j : Bool → V2 → X}
    (P : ∀ b, uY e (R \ U.map '' akT r) (j b))
    (F : Bool → V2 × ℝ → X) (ρ : Bool → ℝ)
    (hρ : ∀ b, 0 < ρ b) (hρr : ∀ b, ρ b < r) (hwρ : ∀ b, w/ρ b ≤ 1)
    (hmark : ∀ b, ∀ z ∈ Rim, ∀ s ∈ J,
      (P b).map (z,s) = F b (z,(w/ρ b)*s))
    (amI : ∀ side b : Bool, ∀ t ∈ I, ∀ s ∈ J,
      F side (aCo b t,s) = aIW U r (ρ side) 0 1 side b (s,t))
    (ahi : ∀ side, ∀ z ∈ Rim, ∀ s ∈ J,
      F side (z,s) ∈ U.map '' arn r ↔ ∃ b : Bool, ∃ t ∈ I, z = aCo b t)
    (hdis : Disjoint (P false).wR (P true).wR) :
    (∀ i k : Fin 8, i.val+1=k.val →
      ((aOc U (P false) (P true) r w i) '' Rect) ∩
        ((aOc U (P false) (P true) r w k) '' Rect) =
        (aOc U (P false) (P true) r w i) '' ({1} ×ˢ I)) ∧
    (((aOc U (P false) (P true) r w 0) '' Rect) ∩
      ((aOc U (P false) (P true) r w 7) '' Rect) =
      (aOc U (P false) (P true) r w 0) '' ({0} ×ˢ I)) ∧
    ∀ i k : Fin 8, i.val+1<k.val → ¬(i=0 ∧ k=7) →
      Disjoint ((aOc U (P false) (P true) r w i) '' Rect)
        ((aOc U (P false) (P true) r w k) '' Rect) := by
  have hwr : w/2 < r := by
    have h := (div_le_iff₀ (hρ false)).mp (hwρ false)
    linarith [hρr false]
  have bNL (i : Bool × Bool) (b : Bool) :
      cjw U r (w/2) i b '' Rect = U.map '' panel r (w/2) i :=
    (ney U hR he (by linarith : 0 < w/2) hwr hr1 i b).2.2.1
  have bmt (g : P2 → X) : (g ∘ cM6) '' Rect = g '' Rect := by
    rw [image_comp,nez.image_eq]
  have hcap (side negative : Bool) (i : Bool × Bool) :
      (a8t (P side) (bEm negative) '' Rect) ∩ (U.map '' panel r (w/2) i) =
        if cW3 side negative i then
          a8t (P side) (bEm negative) '' ({if cxu side i then 0 else 1} ×ˢ I)
        else ∅ := by
    have h := acoS U hR he (hρ side) (hρr side) hr1
      (div_pos hw (hρ side)) (hwρ side) (Or.inl ⟨rfl,rfl⟩) (P side) (F side)
      side negative (hmark side) (amI side) (ahi side) i
    simpa only [mul_div_cancel₀ _ (hρ side).ne'] using h
  have kO (side negative : Bool) (i : Bool × Bool) (hn : ¬cW3 side negative i) :
      Disjoint (a8t (P side) (bEm negative) '' Rect) (U.map '' panel r (w/2) i) := by
    rw [disjoint_iff_inter_eq_empty,hcap,if_neg hn]
  have hpp := (rya U (by linarith : 0 < w/2) hwr hr1).2.2.2
  have hcc := acoT P hdis
  obtain ⟨ajN,lZ⟩ := nd8 U P F ρ hw hρ hwρ hmark amI
  have u6 (i k : Fin 8) (hik : i.val+1=k.val) :
      aOc U (P false) (P true) r w i '' ({1} ×ˢ I) =
        aOc U (P false) (P true) r w k '' ({0} ×ˢ I) :=
    rzu _ _ (ajN i k hik)
  have j6 := rzu _ _ lZ
  have h01 := u6 0 1 (by decide)
  have h23 := u6 2 3 (by decide)
  have h45 := u6 4 5 (by decide)
  have h67 := u6 6 7 (by decide)
  change cjw U r (w/2) (false,false) true '' ({1} ×ˢ I) =
    (a8t (P true) (-1/2) ∘ cM6) '' ({0} ×ˢ I) at h01
  change cjw U r (w/2) (true,false) false '' ({1} ×ˢ I) =
    (a8t (P false) (1/2) ∘ cM6) '' ({0} ×ˢ I) at h23
  change cjw U r (w/2) (false,true) false '' ({1} ×ˢ I) =
    a8t (P true) (1/2) '' ({0} ×ˢ I) at h45
  change cjw U r (w/2) (true,true) true '' ({1} ×ˢ I) =
    a8t (P false) (-1/2) '' ({0} ×ˢ I) at h67
  change a8t (P false) (-1/2) '' ({1} ×ˢ I) =
    cjw U r (w/2) (false,false) true '' ({0} ×ˢ I) at j6
  constructor
  · intro i k hik
    fin_cases i <;> fin_cases k <;> norm_num at hik
    all_goals simp only [aOc,Matrix.cons_val_zero',Matrix.cons_val_succ']
    · rw [h01,bNL,bmt,image_comp,krW,sub_zero,inter_comm]
      simpa [bEm,cW3,cxu,neg_div] using hcap true true (false,false)
    · rw [bmt,bNL,image_comp,krW,sub_self]
      simpa [bEm,cW3,cxu,neg_div] using hcap true true (true,false)
    · rw [h23,bNL,bmt,image_comp,krW,sub_zero,inter_comm]
      simpa [bEm,cW3,cxu] using hcap false false (true,false)
    · rw [bmt,bNL,image_comp,krW,sub_self]
      simpa [bEm,cW3,cxu] using hcap false false (false,true)
    · rw [h45,bNL,inter_comm]
      simpa [bEm,cW3,cxu] using hcap true false (false,true)
    · rw [bNL]
      simpa [bEm,cW3,cxu] using hcap true false (true,true)
    · rw [h67,bNL,inter_comm]
      simpa [bEm,cW3,cxu,neg_div] using hcap false true (true,true)
  constructor
  · change (cjw U r (w/2) (false,false) true '' Rect) ∩
      (a8t (P false) (-1/2) '' Rect) =
      cjw U r (w/2) (false,false) true '' ({0} ×ˢ I)
    rw [← j6,bNL,inter_comm]
    simpa [bEm,cW3,cxu,neg_div] using hcap false true (false,false)
  · intro i k hik hnot
    fin_cases i <;> fin_cases k <;> norm_num at hik
    all_goals try norm_num at hnot
    all_goals try exact False.elim (hnot (by decide))
    all_goals
      simp only [aOc,Matrix.cons_val_zero',Matrix.cons_val_succ',bmt,bNL,neg_div]
      first
      | apply hpp; decide
      | exact @hcc (true,true) (false,false) (by decide)
      | exact @hcc (true,true) (true,false) (by decide)
      | exact @hcc (true,true) (false,true) (by decide)
      | exact @hcc (false,false) (true,false) (by decide)
      | exact @hcc (false,false) (false,true) (by decide)
      | exact @hcc (true,false) (false,true) (by decide)
      | apply kO false false; decide
      | apply kO true true; decide
      | apply Disjoint.symm; apply kO false false; decide
      | apply Disjoint.symm; apply kO false true; decide
      | apply Disjoint.symm; apply kO true false; decide
end PoincareMT.aY.dO.Annuli.bsa
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli.aqN
local notation "P2" => (ℝ × ℝ)
local notation "J" => Icc (0 : ℝ) 1
def aPo : Set P2 := Icc (-(1/2 : ℝ)) (3/2) ×ˢ Icc (0 : ℝ) (1/2)
def cxt (w : ℝ) : Set P2 := J ×ˢ Icc (0 : ℝ) w
def gdV : Set P2 := J ×ˢ {(0 : ℝ)}
private theorem iWr {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    c8 P2 (Icc a b ×ˢ Icc c d) (frontier (Icc a b ×ˢ Icc c d)) := by
  have h := (aa2 hab).prod (aa2 hcd)
  rwa [← h.aGR rfl] at h
theorem acjJ : c8 ℝ gdV {(0,0),(1,0)} := by
  let A : ℝ →ᴬ[ℝ] P2 :=
    (ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap.prod (ContinuousAffineMap.const ℝ ℝ 0)
  have hball := aa2 (show (0 : ℝ) < 1 from zero_lt_one)
  have bkM := hball
  obtain ⟨_,_,_,_,_,_,⟨_,⟨K,hK,hKs,_⟩,_⟩,_⟩ := hball
  have hA : fF A J :=
    ⟨K,hK,hKs,K.wY A⟩
  have hAi : InjOn A J := fun _ _ _ _ heq => congrArg Prod.fst heq
  have himage : A '' J = gdV := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩; exact ⟨ht,rfl⟩
    · rintro ⟨hx,hz⟩
      exact ⟨x.1,hx,Prod.ext rfl hz.symm⟩
  have h := bkM.image hA hAi
  simpa [himage,image_pair,A] using h
theorem acjI {w : ℝ} (hw : 0 < w) (biW : w < 1/2)
    {g : P2 → P2} (hg : fF g (cxt w))
    (hgi : InjOn g (cxt w))
    (hmap : MapsTo g (cxt w)
      (Ioo (-(1/2 : ℝ)) (3/2) ×ˢ Ico (0 : ℝ) (1/2)))
    (hcenter : ∀ t ∈ J, g (t,0) = (t,0))
    (hzero : ∀ p ∈ cxt w, (g p).2=0 ↔ p.2=0) :
    ∃ H : aPo ≃ₜ aPo, H.f8 ∧
      (∀ p : cxt w, (H ⟨p,by
        exact ⟨⟨by linarith [p.property.1.1],by linarith [p.property.1.2]⟩,
          ⟨p.property.2.1,p.property.2.2.trans biW.le⟩⟩⟩ : P2) = g p) ∧
      (∀ p : aPo, (p : P2) ∈ frontier aPo → H p = p) ∧
      (∀ p : aPo, (p : P2) ∈ cxt w ↔
        (H p : P2) ∈ g '' cxt w) := by
  have hs : c8 P2 aPo (frontier aPo) :=
    iWr (by norm_num) (by norm_num)
  have hd : c8 P2 (cxt w) (frontier (cxt w)) :=
    iWr zero_lt_one hw
  have hds : cxt w ⊆ aPo := by
    intro p hp
    exact ⟨⟨by linarith [hp.1.1],by linarith [hp.1.2]⟩,hp.2.1,hp.2.2.trans biW.le⟩
  have hub : gdV ⊆ frontier (cxt w) := by
    intro p hp
    rw [cxt,cji zero_le_one hw.le]
    exact Or.inl (Or.inl hp)
  have huq : gdV ⊆ frontier aPo := by
    intro p hp
    rw [aPo,cji (by norm_num) (by norm_num)]
    exact Or.inl (Or.inl ⟨⟨by linarith [hp.1.1],by linarith [hp.1.2]⟩,hp.2⟩)
  have kS (p : P2) (hp : p ∈ cxt w) :
      p ∈ frontier aPo ↔ p ∈ gdV := by
    constructor
    · intro h
      rw [aPo,cji (by norm_num) (by norm_num)] at h
      rcases h with (h | h) | (h | h)
      · exact ⟨hp.1,h.2⟩
      · have hh : p.2=1/2 := h.2
        exfalso; linarith [hp.2.2]
      · have hh : p.1= -(1/2 : ℝ) := h.1
        exfalso; linarith [hp.1.1]
      · have hh : p.1=3/2 := h.1
        exfalso; linarith [hp.1.2]
    · exact fun hp => huq hp
  have iWs (p : P2) (hp : p ∈ cxt w) :
      g p ∈ frontier aPo ↔ p ∈ gdV := by
    have hm := hmap hp
    have hz : (g p).2=0 ↔ p ∈ gdV := (hzero p hp).trans
      (by exact ⟨fun h => ⟨hp.1,h⟩,fun h => h.2⟩)
    constructor
    · intro h
      rw [aPo,cji (by norm_num) (by norm_num)] at h
      apply hz.mp
      rcases h with (h | h) | (h | h)
      · exact h.2
      · have hh : (g p).2=1/2 := h.2
        exfalso; linarith [hm.2.2]
      · have hh : (g p).1= -(1/2 : ℝ) := h.1
        exfalso; linarith [hm.1.1]
      · have hh : (g p).1=3/2 := h.1
        exfalso; linarith [hm.1.2]
    · intro h
      rw [aPo,cji (by norm_num) (by norm_num)]
      exact Or.inl (Or.inl ⟨Ioo_subset_Icc_self hm.1,hz.mpr h⟩)
  exact rew hs hd hds acjJ hub huq
    (by simp) kS hg hgi
    (fun p hp => ⟨Ioo_subset_Icc_self (hmap hp).1,Ico_subset_Icc_self (hmap hp).2⟩)
    (fun p hp => by
      have heq : p=(p.1,0) := Prod.ext rfl hp.2
      exact (congrArg g heq).trans ((hcenter p.1 hp.1).trans heq.symm)) iWs
end PoincareMT.aY.dO.Annuli.aqN
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
noncomputable section
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli.bgt
open aht aht.aAr aqN aef
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) 1
local notation "J" => Icc (-1 : ℝ) 1
local notation "Rim" => sphere (0 : V2) 1
def bRp (r : ℝ) : Option Bool → Set P2
  | none => bbB r
  | some _ => bRo
variable {X ι : Type*} [Qa X] [T2Space X]
  {e : ι → Qb X V3} {R W Q : Set X}
  {S T C D : Set P2} {f₀ f₁ : P2 → X} {j : Bool → V2 → X}
def bgv (U : af0 e R W S T C D f₀ f₁)
    (P : ∀ b, uY e Q (j b)) : Option Bool → P2 × ℝ → X
  | none => U.map
  | some b => a40 (P b)
def a0g (U : af0 e R W S T C D f₀ f₁)
    (P : ∀ b, uY e Q (j b)) (r : ℝ) (i : Option Bool) :
    bRp r i × I → X := fun z => bgv U P i (z.1,z.2)
def a4Z (U : af0 e R W S T C D f₀ f₁)
    (P : ∀ b, uY e Q (j b)) (r : ℝ) (i : Option Bool) :
    bRp r i → X := fun z => bgv U P i (z,0)
theorem ry3
    (U : af0 e R W S T C D f₀ f₁)
    (hR : Qe R) (he : j3 e R)
    {r w : ℝ} (hw : 0 < w) (hr1 : r ≤ 1)
    (P : ∀ b, uY e (R \ U.map '' akT r) (j b))
    (F : Bool → V2 × ℝ → X) (ρ : Bool → ℝ)
    (hρ : ∀ b, 0 < ρ b) (hρr : ∀ b, ρ b < r) (hwρ : ∀ b, w/ρ b ≤ 1)
    (hmark : ∀ b, ∀ z ∈ Rim, ∀ s ∈ J, (P b).map (z,s) = F b (z,(w/ρ b)*s))
    (amI : ∀ side b : Bool, ∀ t ∈ I, ∀ s ∈ J,
      F side (aCo b t,s) = aIW U r (ρ side) 0 1 side b (s,t))
    (ahi : ∀ side, ∀ z ∈ Rim, ∀ s ∈ J,
      F side (z,s) ∈ U.map '' arn r ↔ ∃ b : Bool, ∃ t ∈ I, z = aCo b t)
    (hdis : Disjoint (P false).wR (P true).wR) :
    ∃ H : (⋃ i, range (a4Z U P r i)) × I ≃ₜ
        (⋃ i, range (a0g U P r i)),
      (∀ i x t, (H (⟨a4Z U P r i x,mem_iUnion.mpr ⟨i,mem_range_self x⟩⟩,t) : X) =
        a0g U P r i (x,t)) ∧
      (∀ x, (H (x,⟨0,by norm_num⟩) : X) = x) ∧
      ∀ i, e5 e (bgv U P i) (bRp r i ×ˢ I) := by
  have hr : 0 < r := (hρ false).trans (hρr false)
  have hpl (i : Option Bool) :
      e5 e (bgv U P i) (bRp r i ×ˢ I) := by
    cases i with
    | none => exact (i2o U hr hr1).1
    | some b => exact (cW2 (P b)).1
  have hi (i : Option Bool) : Function.Injective (a0g U P r i) := by
    have hinj : InjOn (bgv U P i) (bRp r i ×ˢ I) := by
      cases i with
      | none => exact (aht.af0.ej0 U hr hr1).2.1
      | some b =>
        intro x hx y hy hxy
        exact congrArg Subtype.val ((cW2 (P b)).2.1.injective
          (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) hxy)
    intro x y hxy
    have h := hinj ⟨x.1.property,x.2.property⟩ ⟨y.1.property,y.2.property⟩ hxy
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  have hc (i : Option Bool) : Qm (a0g U P r i) :=
    (hpl i).continuousOn.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)) (fun z => ⟨z.1.property,z.2.property⟩)
  have mD (side : Bool) (x : bRp r none) (y : bRp r (some side)) (s t : I) :
      a0g U P r none (x,s) = a0g U P r (some side) (y,t) ↔
        a4Z U P r none x = a4Z U P r (some side) y ∧ s = t := by
    have h := acmI U hR he (hρ side) (hρr side) hr1 hw
      (hwρ side) (P side) (F side) side (hmark side) (amI side) (ahi side)
      x.property y.property s.property t.property
    simpa only [a0g,bgv,a4Z,Subtype.ext_iff] using h
  have hrange (b : Bool) : range (a0g U P r (some b)) ⊆ (P b).wR := by
    rintro _ ⟨⟨x,t⟩,rfl⟩
    rw [← (cW2 (P b)).2.2.2]
    exact ⟨((x : P2),(t : ℝ)),⟨x.property,t.property⟩,rfl⟩
  have hsep : Disjoint (range (a0g U P r (some false)))
      (range (a0g U P r (some true))) := hdis.mono (hrange false) (hrange true)
  have biL : ∀ i j (x : bRp r i) (y : bRp r j) (s t : I),
      a0g U P r i (x,s) = a0g U P r j (y,t) ↔
        a4Z U P r i x = a4Z U P r j y ∧ s = t := by
    intro i j x y s t
    cases i with
    | none =>
      cases j with
      | none => exact bRq.i2s (hi none) x y s t
      | some b => exact mD b x y s t
    | some a =>
      cases j with
      | none => simpa only [eq_comm] using mD a y x t s
      | some b =>
        cases a <;> cases b
        · exact bRq.i2s (hi _) x y s t
        · exact bRq.ry6 hsep x y s t
        · exact bRq.ry6 hsep.symm x y s t
        · exact bRq.i2s (hi _) x y s t
  letI (i : Option Bool) : CompactSpace (bRp r i) :=
    isCompact_iff_compactSpace.mp (by cases i <;> exact isCompact_Icc.prod isCompact_Icc)
  obtain ⟨H,hvalue,hzero⟩ := bRq.rza
    (fun i => bRp r i) (a4Z U P r) (a0g U P r) hc
    (fun _ _ => rfl) biL
  exact ⟨H,hvalue,hzero,hpl⟩
end PoincareMT.aY.dO.Annuli.bgt
end
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli.bsa
open aht aht.aAr aqN aef
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (0 : ℝ) 1
local notation "J" => Icc (-1 : ℝ) 1
theorem nec
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3} {R W : Set X}
    {S T C D : Set P2} {f₀ f₁ : P2 → X}
    (U : af0 e R W S T C D f₀ f₁)
    (hR : IsCompact R) (he : j3 e R)
    {r w : ℝ} (hw : 0 < w) (hr1 : r ≤ 1)
    {j : Bool → V2 → X}
    (P : ∀ b, uY e (R \ U.map '' akT r) (j b))
    (F : Bool → V2 × ℝ → X) (ρ : Bool → ℝ)
    (hρ : ∀ b, 0 < ρ b) (hρr : ∀ b, ρ b < r) (hwρ : ∀ b, w/ρ b ≤ 1)
    (hmark : ∀ b, ∀ z ∈ Rim, ∀ s ∈ J,
      (P b).map (z,s) = F b (z,(w/ρ b)*s))
    (amI : ∀ side b : Bool, ∀ t ∈ I, ∀ s ∈ J,
      F side (aCo b t,s) = aIW U r (ρ side) 0 1 side b (s,t))
    (ahi : ∀ side, ∀ z ∈ Rim, ∀ s ∈ J,
      F side (z,s) ∈ U.map '' arn r ↔ ∃ b : Bool, ∃ t ∈ I, z = aCo b t)
    (Q₁ : uY e (P false).vY (j true))
    (hmap : Q₁.map = (P true).map)
    (hdis : Disjoint (P false).wR Q₁.wR)
    (aEU : IsOpen ((Subtype.val : ↥(R \ U.map '' akT r) → X) ⁻¹'
      (P false).acw))
    (bkR : IsOpen ((Subtype.val : (P false).vY → X) ⁻¹' Q₁.acw)) :
    let N := U.map '' aS6 r ∪ ((P false).wR ∪ (P true).wR)
    let A := (⋃ i : Bool × Bool, U.map '' panel r (w/2) i) ∪
      ((P false).agy ∪ (P true).agy)
    N ∩ Q₁.vY = A ∧ N ∪ Q₁.vY = R ∧
      (U.map '' aS6 r) ∩ Q₁.vY = ⋃ i : Bool × Bool, U.map '' panel r (w/2) i ∧
      (∀ b, (P b).wR ∩ Q₁.vY = (P b).agy) ∧
      (∀ x ∈ U.map '' aS6 r, x ∈ Q₁.vY ↔
        x ∈ ⋃ i : Bool × Bool, U.map '' panel r (w/2) i) ∧
      ∀ b x, x ∈ (P b).wR → (x ∈ Q₁.vY ↔ x ∈ (P b).agy) := by
  dsimp only
  have hr : 0 < r := (hρ false).trans (hρr false)
  have hQ := aht.af0.dKq U hR he hr hr1
  obtain ⟨hc₀,_,hf₀,hi₀,hu₀,_⟩ := (P false).a9y hQ aEU
  obtain ⟨_,_,hf₁,hi₁,hu₁,_⟩ := Q₁.a9y hc₀ bkR
  obtain ⟨_,_,ajU,bpj,hcover⟩ :=
    aht.af0.ndW U hR he hr hr1
      (P false) Q₁ hdis hf₀ hf₁ hi₀ hu₀ hi₁ hu₁
  have dRt : Q₁.acw = (P true).acw := by
    simp only [uY.acw,hmap]
  have krN : Q₁.agy = (P true).agy := by
    simp only [uY.agy,hmap]
  have d4R : Q₁.wR = (P true).wR := by
    simp only [uY.wR,hmap]
  rw [dRt,i2k U hR he hw hr1 P F ρ hρ hρr
    hwρ hmark amI ahi] at ajU
  rw [← e5n.eEM,← e5n.eEM,
    d4R,krN] at bpj
  rw [d4R] at hcover
  have fO : (P false).wR ∩ Q₁.vY = (P false).agy := by
    have acmK : (P false).agy ⊆ (P false).wR := by
      rw [← (P false).b7A]
      exact sdiff_subset
    have acmL : Q₁.acw ⊆ Q₁.wR :=
      image_mono (prod_mono Subset.rfl Ioo_subset_Icc_self)
    ext x
    constructor
    · intro hx
      exact hi₀.subset ⟨hx.1,hx.2.1⟩
    · intro hx
      have hh := hi₀.symm.subset hx
      exact ⟨hh.1,hh.2,fun hopen ↦ disjoint_left.mp hdis (acmK hx) (acmL hopen)⟩
  have af9 (b : Bool) : (P b).wR ∩ Q₁.vY = (P b).agy := by
    cases b
    · exact fO
    · simpa only [d4R,krN] using hi₁
  refine ⟨?_,hcover,ajU,af9,?_,?_⟩
  · rw [union_inter_distrib_right,ajU,bpj]
  · intro x hx
    exact ⟨fun hy ↦ ajU.subset ⟨hx,hy⟩,fun hy ↦ (ajU.symm.subset hy).2⟩
  · intro b x hx
    exact ⟨fun hy ↦ (af9 b).subset ⟨hx,hy⟩,fun hy ↦ ((af9 b).symm.subset hy).2⟩
end PoincareMT.aY.dO.Annuli.bsa
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
  [Nonempty (F.slice T).carrier]
noncomputable def aab1 (x : azS F T hT) :
    ak4 (av7 (dHs F T hT) x)
      (F.slice (F.event T hT).kQ) univ
      (connectedComponentIn (F.event T hT).acuᶜ x.val) := by
  let J := cDF (eA0 (dHs F T hT) x)
    (eA3
      (c4e (F.slice (F.event T hT).kQ) (azS F T hT) x)
      (connectedComponent x) (subset_univ _))
  have htarget :
      (c4e (F.slice (F.event T hT).kQ)
        (azS F T hT) x).map '' connectedComponent x =
      connectedComponentIn (F.event T hT).acuᶜ x.val :=
    (connectedComponentIn_eq_image
      (show x.val ∈ (F.event T hT).acuᶜ from x.property)).symm
  exact {
    map := J.map
    inverse := J.inverse
    aoi := J.aoi.trans htarget
    axZ := by simpa only [← htarget] using J.axZ
    tA := J.tA
    z7 := by simpa only [← htarget] using J.z7
    agA := J.agA
    yF := by simpa only [← htarget] using J.yF }
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
structure mAM (P : ∀ i, auV F T hT i)
    (x : azS F T hT) (Q : l5.{u}) where
  region : Set Q.carrier
  gPZ : IsOpen region
  connected : IsConnected region
  identify : ak4 Q (av7 (dHs F T hT) x)
    region univ
  sphere : b2U F T hT P x → aZ → Q.carrier
  inx : ∀ i, Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ (sphere i)
  bTw : ∀ i j, i ≠ j → Disjoint (range (sphere i)) (range (sphere j))
  frontier_eq : frontier region = ⋃ i, range (sphere i)
  collar : b2U F T hT P x → Qb e8 Q.carrier
  b7j : ∀ i, Qi CylModel (𝓡 3) ∞ (collar i) (collar i).source
  b7k : ∀ i, Qi (𝓡 3) CylModel ∞ (collar i).symm (collar i).target
  width : b2U F T hT P x → ℝ
  anr : ∀ i, 0 < width i
  f49 : ∀ i, univ ×ˢ Ioo (-width i) (width i) ⊆ (collar i).source
  cUP : ∀ i z, collar i (z, 0) = sphere i z
  do5 : ∀ i (z : aZ) (s : ℝ), 0 < s → s < width i →
    collar i (z, s) ∈ region
  dSZ : ∀ i (z : aZ) (s : ℝ), -width i < s → s < 0 →
    collar i (z, s) ∉ closure region
  iK8 : ∀ i (z : aZ) (s : ℝ), 0 < s → s < width i →
    (identify.map (collar i (z, s))).val.val = (P i.val).collar (z, s)
theorem kaL
    (P : ∀ i, auV F T hT i) (x : azS F T hT)
    (Q : l5.{u})
    (e : Qb (F.slice (F.event T hT).kQ).carrier
      Q.carrier)
    (he : Qi (𝓡 3) (𝓡 3) ∞ e e.source)
    (hi : Qi (𝓡 3) (𝓡 3) ∞ e.symm e.target)
    (hsource : closure (connectedComponentIn (F.event T hT).acuᶜ x.val) ⊆
      e.source) :
    ∃ R : mAM F T hT P x Q,
      R.region = e '' connectedComponentIn (F.event T hT).acuᶜ x.val := by
  classical
  let Ω := connectedComponentIn (F.event T hT).acuᶜ x.val
  have kaM : Ω ⊆ e.source := subset_closure.trans hsource
  let U := e '' Ω
  have aab2 : IsOpen Ω := by
    let : LocallyConnectedSpace (F.slice (F.event T hT).kQ).carrier :=
      ChartedSpace.locallyConnectedSpace cZ _
    exact (F.event T hT).bq8.isClosed.isOpen_compl.connectedComponentIn
  have hU : IsOpen U := e.isOpen_image_of_subset_source aab2 kaM
  have hconnected : IsConnected U :=
    (isConnected_connectedComponentIn_iff.mpr x.property).image _
      (e.continuousOn.mono kaM)
  let E₀ := aab1 F T hT x
  let J := eA3 (mzC e he hi) Ω kaM
  let E := bYu (cDF E₀ J)
  let c : b2U F T hT P x →
      Qb e8 Q.carrier :=
    fun i => (P i.val).b7v.trans e
  have hc (i) : Qi CylModel (𝓡 3) ∞ (c i) (c i).source :=
    he.comp ((fr5 F T hT i.val (P i.val).anr
      (P i.val).bQE (P i.val).ccL).mono inter_subset_left) inter_subset_right
  have hci (i) : Qi (𝓡 3) CylModel ∞ (c i).symm (c i).target :=
    (iKy F T hT i.val (P i.val).anr
      (P i.val).bQE (P i.val).ccL).comp
        (hi.mono inter_subset_left) inter_subset_right
  have cZu (i : b2U F T hT P x) (z : aZ) :
      (z, (0 : ℝ)) ∈ (c i).source := by
    refine ⟨by simp [auV.b7v], ?_⟩
    exact hsource (((P i.val).mAI x z).mpr i.property)
  choose d hd aa9 using fun i =>
    aab3 (c i).open_source (0 : ℝ) (cZu i)
  let δ := fun i => min (d i) 1
  have hδ (i) : 0 < δ i := lt_min (hd i) zero_lt_one
  have hδ1 (i) : δ i ≤ 1 := min_le_right _ _
  have bmz (i) : univ ×ˢ Ioo (-δ i) (δ i) ⊆ (c i).source := by
    intro z hz
    apply aa9 i
    refine ⟨mem_univ _, ?_⟩
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact (abs_lt.mpr hz.2).trans_le (min_le_left _ _)
  let f : b2U F T hT P x → aZ → Q.carrier :=
    fun i z => c i (z, 0)
  have hf (i) : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ (f i) :=
    (c i).jea (hc i) (hci i)
      (ContinuousLinearEquiv.ofFinrankEq (by simp)) 0 (cZu i)
  have qHq (i : b2U F T hT P x) (z : aZ) (s : ℝ)
      (hs : 0 < s) (hsδ : s < δ i) : (P i.val).collar (z, s) ∈ Ω :=
    (P i.val).qHc x i.property
      ⟨(z, s), ⟨mem_univ _, hs, hsδ.trans_le (hδ1 i)⟩, rfl⟩
  have mo (i) (z : aZ) (s : ℝ) (hs : 0 < s) (hsδ : s < δ i) :
      c i (z, s) ∈ U := ⟨(P i.val).collar (z, s), qHq i z s hs hsδ, rfl⟩
  have abH (i : b2U F T hT P x) (z : aZ) (s : ℝ)
      (hsδ : -δ i < s) (hs : s < 0) : c i (z, s) ∉ closure U := by
    intro hy
    rw [← gP3 e
      (f46 F T hT x.val) hsource] at hy
    obtain ⟨w, hw, hew⟩ := hy
    have hcs := bmz i (show (z, s) ∈ univ ×ˢ Ioo (-δ i) (δ i) from
      ⟨mem_univ _, hsδ, hs.trans (hδ i)⟩)
    have hwc : w = (P i.val).collar (z, s) := e.injOn (hsource hw) hcs.2 hew
    have hcl : (P i.val).collar (z, s) ∈ closure (F.event T hT).acuᶜ :=
      hwc ▸ closure_mono (connectedComponentIn_subset _ _) hw
    rw [closure_compl] at hcl
    exact hcl ((P i.val).eZE
      ⟨(z, s), ⟨mem_univ _, by linarith [hδ1 i], hs⟩, rfl⟩)
  have acM (i) (z : aZ) (s : ℝ) (hs : 0 < s) (hsδ : s < δ i) :
      (E.map (c i (z, s))).val.val = (P i.val).collar (z, s) := by
    have hp := qHq i z s hs hsδ
    change (E₀.inverse (e.symm (e ((P i.val).collar (z, s))))).val.val = _
    rw [e.left_inv (kaM hp)]
    exact E₀.z7 hp
  have afW : frontier U = ⋃ i, range (f i) := by
    rw [← aab4 e
      (f46 F T hT x.val) hsource]
    rw [aabD F T hT P x, image_iUnion]
    apply iUnion_congr
    intro i
    rw [← (P i.val).eA4, ← image_comp]
    ext y
    constructor
    · rintro ⟨⟨z, s⟩, ⟨_, hs⟩, rfl⟩
      have hs0 : s = 0 := hs
      subst s
      exact mem_range_self z
    · rintro ⟨z, rfl⟩
      exact ⟨(z, 0), by simp, rfl⟩
  have hdisjoint (i j : b2U F T hT P x) (hij : i ≠ j) :
      Disjoint (range (f i)) (range (f j)) := by
    apply disjoint_left.mpr
    rintro y ⟨z, hz⟩ ⟨w, hw⟩
    have hcenter : (P i.val).collar (z, 0) = (P j.val).collar (w, 0) :=
      e.injOn (cZu i z).2 (cZu j w).2 (hz.trans hw.symm)
    exact disjoint_left.mp ((P i.val).f4P (P j.val)
      (fun h => hij (Subtype.ext h)))
        ⟨(z, 0), by simp, rfl⟩ ⟨(w, 0), by simp, hcenter.symm⟩
  exact ⟨{
    region := U
    gPZ := hU
    connected := hconnected
    identify := E
    sphere := f
    inx := hf
    bTw := hdisjoint
    frontier_eq := afW
    collar := c
    b7j := hc
    b7k := hci
    width := δ
    anr := hδ
    f49 := bmz
    cUP := fun _ _ => rfl
    do5 := mo
    dSZ := abH
    iK8 := acM }, rfl⟩
theorem iLb
    (P : ∀ i, auV F T hT i) (x : azS F T hT)
    (e : OpenPartialHomeomorph (F.slice (F.event T hT).kQ).carrier
      aqG.{u}.carrier)
    (he : ContMDiffOn (𝓡 3) (𝓡 3) ∞ e e.source)
    (hi : ContMDiffOn (𝓡 3) (𝓡 3) ∞ e.symm e.target)
    (hsource : closure (connectedComponentIn (F.event T hT).acuᶜ x.val) ⊆
      e.source) :
    let A := av7 (aN6 F T hT P)
      (azT F T hT P x)
    Nonempty (a4J A) ∧
      Nonempty (aAG (fun _ : Fin 1 => A) A) := by
  obtain ⟨R, _⟩ := kaL F T hT P x aqG e he hi hsource
  obtain ⟨_, _, aab5, mAS⟩ := aaav F T hT P x
    R.gPZ R.connected R.identify R.sphere R.inx R.bTw
    R.frontier_eq R.collar R.b7j R.b7k R.width R.anr
    R.f49 R.cUP R.do5 R.iK8
  exact ⟨aab5, mAS⟩
end PoincareMT.M38
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable {A : l5.{u}} (C : bhy A.carrier)
  (f g : e8 → A.carrier)
theorem qIM (z : aZ) :
    bwG C f g (z, 3) = C.collar (-z, 0) := by
  rw [f5g C f g (by norm_num), mBp]
private theorem qIN (z : aZ) (t : ℝ) :
    bwG C f g (-z, -t) =
      bwG C f g (-z, 4 - t) := by
  have h := gQe C f g (-z) (-t) 1
  simp only [one_smul] at h
  have harg : -t + 4 = 4 - t := by ring
  simpa only [harg] using h.symm
theorem aaeT
    (hfr : ∀ p, f (-p.1, -p.2) = f p) (hgr : ∀ p, g (-p.1, -p.2) = g p)
    (p : e8) :
    bwG C f g (-p.1, -p.2) = bwG C f g p := by
  have gsX (z : aZ) (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 4) :
      bwG C f g (-z, -t) = bwG C f g (z, t) := by
    rcases lt_trichotomy t 1 with ht₁ | ht₁ | ht₁
    · rw [iLq C f g
        ⟨by linarith, by linarith [ht.1]⟩,
        iLq C f g ⟨by linarith [ht.1], ht₁⟩]
      exact hfr (z, t)
    · subst t
      rw [qIN C f g, show (4 : ℝ) - 1 = 3 by norm_num,
        qIM, neg_neg, mBg]
    · rw [qIN C f g]
      rcases lt_trichotomy t 3 with ht₃ | ht₃ | ht₃
      · rw [mBf C f g ⟨by linarith, by linarith⟩,
          mBf C f g ⟨ht₁, ht₃⟩]
        convert hgr (z, 2 - t) using 1
        congr 2
        ring
      · subst t
        rw [show (4 : ℝ) - 3 = 1 by norm_num,
          mBg, qIM]
      · rw [iLq C f g
          ⟨by linarith [ht.2], by linarith⟩,
          f5g C f g ht,
          iLs C f g ht₃]
        convert hfr (z, t - 4) using 1
        congr 2
        ring
  let r := toIcoMod (by norm_num : (0 : ℝ) < 4) 0 p.2
  let n := toIcoDiv (by norm_num : (0 : ℝ) < 4) 0 p.2
  have hr : r ∈ Ico (0 : ℝ) 4 := toIcoMod_mem_Ico' _ _
  have he : p.2 = r + n • (4 : ℝ) := (toIcoMod_add_toIcoDiv_zsmul _ _ _).symm
  have hne : -p.2 = -r + (-n) • (4 : ℝ) := by rw [he, neg_smul]; ring
  change bwG C f g (-p.1, -p.2) =
    bwG C f g (p.1, p.2)
  rw [hne, he, gQe, gQe]
  exact gsX p.1 r hr
theorem aaeU
    (hfr : ∀ p, f (-p.1, -p.2) = f p) (hgr : ∀ p, g (-p.1, -p.2) = g p)
    {x y : e8} (h : cDE 4 x y) :
    bwG C f g x = bwG C f g y := by
  rcases h with ⟨n, h | h⟩
  · have he : x = (y.1, y.2 + n • (4 : ℝ)) := by
      apply Prod.ext
      · exact h.1
      · simpa only [zsmul_eq_mul] using h.2
    rw [he, gQe]
  · have he : x = (-y.1, -y.2 + n • (4 : ℝ)) := by
      apply Prod.ext
      · exact h.1
      · simpa only [zsmul_eq_mul, sub_eq_add_neg, add_comm] using h.2
    rw [he, gQe]
    exact aaeT C f g hfr hgr y
theorem ka6 (x : e8) :
    (∃ p ∈ univ ×ˢ Ioo (-1 : ℝ) 1,
      bwG C f g x = f p ∧ cDE 4 x p) ∨
    (∃ p ∈ univ ×ˢ Ioo (-1 : ℝ) 1,
      bwG C f g x = g p ∧
        cDE 4 x (p.1, 2 - p.2)) ∨
    (∃ z : aZ, bwG C f g x = C.collar (z, 0) ∧
      cDE 4 x (z, 1)) := by
  let r := toIcoMod (by norm_num : (0 : ℝ) < 4) 0 x.2
  let n := toIcoDiv (by norm_num : (0 : ℝ) < 4) 0 x.2
  have hr : r ∈ Ico (0 : ℝ) 4 := toIcoMod_mem_Ico' _ _
  have he : x.2 = r + (n : ℝ) * 4 := by
    simpa only [zsmul_eq_mul] using (toIcoMod_add_toIcoDiv_zsmul
      (by norm_num : (0 : ℝ) < 4) 0 x.2).symm
  have hx : cDE 4 x (x.1, r) := ⟨n, Or.inl ⟨rfl, he⟩⟩
  have hq : bwG C f g x = ciB C f g (x.1, r) := rfl
  rcases lt_trichotomy r 1 with hr₁ | hr₁ | hr₁
  · exact Or.inl ⟨(x.1, r), ⟨mem_univ _, by constructor <;> linarith [hr.1]⟩,
      hq.trans (iLr C f g hr₁), hx⟩
  · right; right
    refine ⟨x.1, ?_, ?_⟩
    · rw [hq, hr₁, mBh]
    · simpa only [hr₁] using hx
  · rcases lt_trichotomy r 3 with hr₃ | hr₃ | hr₃
    · right; left
      refine ⟨(x.1, 2 - r), ⟨mem_univ _, by constructor <;> linarith⟩,
        hq.trans (iLt C f g ⟨hr₁, hr₃⟩), ?_⟩
      simpa only [sub_sub_cancel] using hx
    · right; right
      refine ⟨-x.1, ?_, hx.trans ?_⟩
      · rw [hq, hr₃, mBp]
      · exact ⟨1, Or.inr ⟨by simp, by dsimp; rw [hr₃]; norm_num⟩⟩
    · left
      refine ⟨(x.1, r - 4), ⟨mem_univ _, by constructor <;> linarith [hr.2]⟩,
        hq.trans (iLs C f g hr₃), hx.trans ?_⟩
      exact ⟨1, Or.inl ⟨rfl, by dsimp; norm_num⟩⟩
theorem aaeV
    (hfi : f '' (univ ×ˢ Ioo (-1 : ℝ) 1) = C.ayh)
    (hgi : g '' (univ ×ˢ Ioo (-1 : ℝ) 1) = C.aGn)
    (hff : ∀ x ∈ univ ×ˢ Ioo (-1 : ℝ) 1, ∀ y ∈ univ ×ˢ Ioo (-1 : ℝ) 1,
      f x = f y ↔ x = y ∨ x = (-y.1, -y.2))
    (hgf : ∀ x ∈ univ ×ˢ Ioo (-1 : ℝ) 1, ∀ y ∈ univ ×ˢ Ioo (-1 : ℝ) 1,
      g x = g y ↔ x = y ∨ x = (-y.1, -y.2))
    {x y : e8}
    (he : bwG C f g x = bwG C f g y) :
    cDE 4 x y := by
  have hF (p : e8) (hp : p ∈ univ ×ˢ Ioo (-1 : ℝ) 1) :
      f p ∈ C.ayh := hfi.subset (mem_image_of_mem _ hp)
  have hG (p : e8) (hp : p ∈ univ ×ˢ Ioo (-1 : ℝ) 1) :
      g p ∈ C.aGn := hgi.subset (mem_image_of_mem _ hp)
  have hS (z : aZ) : C.collar (z, 0) ∈ C.sphere :=
    C.c1S.subset ⟨(z, 0), ⟨mem_univ _, rfl⟩, rfl⟩
  rcases ka6 C f g x with
    ⟨p, hp, hpx, hxr⟩ | ⟨p, hp, hpx, hxr⟩ | ⟨z, hpx, hxr⟩
  · rcases ka6 C f g y with
      ⟨q, hq, hqy, hyr⟩ | ⟨q, hq, hqy, hyr⟩ | ⟨w, hqy, hyr⟩
    · have hpq := (hff p hp q hq).mp (hpx.symm.trans (he.trans hqy))
      apply hxr.trans
      apply cDE.trans _ hyr.symm
      rcases hpq with hpq | hpq
      · exact hpq ▸ cDE.refl 4 q
      · exact ⟨0, Or.inr ⟨congrArg Prod.fst hpq, by simpa using congrArg Prod.snd hpq⟩⟩
    · exact False.elim (disjoint_left.mp C.disjoint (hF p hp)
        ((hpx.symm.trans (he.trans hqy)).symm ▸ hG q hq))
    · exact False.elim (disjoint_left.mp C.bTw (hS w)
        (Or.inl ((hpx.symm.trans (he.trans hqy)) ▸ hF p hp)))
  · rcases ka6 C f g y with
      ⟨q, hq, hqy, hyr⟩ | ⟨q, hq, hqy, hyr⟩ | ⟨w, hqy, hyr⟩
    · exact False.elim (disjoint_left.mp C.disjoint (hF q hq)
        ((hpx.symm.trans (he.trans hqy)) ▸ hG p hp))
    · have hpq := (hgf p hp q hq).mp (hpx.symm.trans (he.trans hqy))
      apply hxr.trans
      apply cDE.trans _ hyr.symm
      rcases hpq with hpq | hpq
      · subst p
        exact cDE.refl 4 _
      · refine ⟨1, Or.inr ⟨congrArg Prod.fst hpq, ?_⟩⟩
        have ht := congrArg Prod.snd hpq
        simp only [Int.cast_one, one_mul]
        change p.2 = -q.2 at ht
        linarith
    · exact False.elim (disjoint_left.mp C.bTw (hS w)
        (Or.inr ((hpx.symm.trans (he.trans hqy)) ▸ hG p hp)))
  · rcases ka6 C f g y with
      ⟨q, hq, hqy, hyr⟩ | ⟨q, hq, hqy, hyr⟩ | ⟨w, hqy, hyr⟩
    · exact False.elim (disjoint_left.mp C.bTw (hS z)
        (Or.inl ((hpx.symm.trans (he.trans hqy)).symm ▸ hF q hq)))
    · exact False.elim (disjoint_left.mp C.bTw (hS z)
        (Or.inr ((hpx.symm.trans (he.trans hqy)).symm ▸ hG q hq)))
    · have hzw := C.dck (x₁ := (z, 0)) (x₂ := (w, 0))
        (by norm_num) (by norm_num) (hpx.symm.trans (he.trans hqy))
      have hangle : z = w := congrArg Prod.fst hzw
      exact hxr.trans (hangle ▸ hyr.symm)
theorem aaeh
    (hfi : f '' (univ ×ˢ Ioo (-1 : ℝ) 1) = C.ayh)
    (hgi : g '' (univ ×ˢ Ioo (-1 : ℝ) 1) = C.aGn)
    (hfr : ∀ p, f (-p.1, -p.2) = f p) (hgr : ∀ p, g (-p.1, -p.2) = g p)
    (hff : ∀ x ∈ univ ×ˢ Ioo (-1 : ℝ) 1, ∀ y ∈ univ ×ˢ Ioo (-1 : ℝ) 1,
      f x = f y ↔ x = y ∨ x = (-y.1, -y.2))
    (hgf : ∀ x ∈ univ ×ˢ Ioo (-1 : ℝ) 1, ∀ y ∈ univ ×ˢ Ioo (-1 : ℝ) 1,
      g x = g y ↔ x = y ∨ x = (-y.1, -y.2)) (x y : e8) :
    bwG C f g x = bwG C f g y ↔
      cDE 4 x y :=
  ⟨aaeV C f g hfi hgi hff hgf,
    aaeU C f g hfr hgr⟩
end PoincareMT.M38
end
