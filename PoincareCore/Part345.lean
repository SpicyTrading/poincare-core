/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part339
import PoincareCore.Part338
import PoincareCore.Part333
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => IsCompact
local notation:max "Qd" => NormedAddCommGroup
local notation:max "Qe" => Continuous
local notation:max "Qf" => AddCircle
local notation:max "Qg" => NormedSpace
local notation:max "Qh" => FundamentalGroup
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.akl.Terminal
open ahp Plane.deX.deY
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
private theorem zzH
    (F : Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞)
    {σ : Real} (hσ : σ ^ 2 = 1)
    (fq : ∀ x ∈ F '' sphere (0 : E2) 1, σ * x 0 < 0) :
    ∀ x ∈ F '' closedBall (0 : E2) 1, σ * x 0 < 0 := by
  let K := F '' closedBall (0 : E2) 1
  have hK : Qc K := (isCompact_closedBall (0 : E2) 1).image F.continuous
  have hne : K.Nonempty := ⟨F 0, mem_image_of_mem F (mem_closedBall_self (by norm_num))⟩
  have hf : Continuous (fun x : E2 => σ * x 0) := by fun_prop
  obtain ⟨m, hm, hmax⟩ := hK.exists_isMaxOn hne hf.continuousOn
  have hmb : m ∈ F '' sphere (0 : E2) 1 := by
    obtain ⟨u, hu, rfl⟩ := hm
    by_contra hn
    have hu' : u ∈ ball (0 : E2) 1 := by
      rw [mem_ball_zero_iff]
      have hun := mem_closedBall_zero_iff.mp hu
      apply lt_of_le_of_ne hun
      intro heq
      exact hn ⟨u, mem_sphere_zero_iff_norm.mpr heq, rfl⟩
    have hopen : IsOpen (F '' ball (0 : E2) 1) :=
      F.toHomeomorph.isOpenMap _ isOpen_ball
    obtain ⟨ε, hε, b4e⟩ := Metric.isOpen_iff.mp hopen (F u) (mem_image_of_mem F hu')
    have gtm : |σ| = 1 := by
      rcases sq_eq_one_iff.mp hσ with hs | hs <;> rw [hs] <;> norm_num
    let y : E2 := F u + EuclideanSpace.single 0 (σ * (ε / 2))
    have hy : y ∈ ball (F u) ε := by
      rw [mem_ball, dist_eq_norm]
      simp only [y, add_sub_cancel_left, PiLp.norm_single, Real.norm_eq_abs,
        abs_mul, gtm, one_mul, abs_of_pos (half_pos hε)]
      linarith
    have hyK : y ∈ K := (image_mono ball_subset_closedBall) (b4e hy)
    have h := hmax hyK
    change σ * (F u 0 + σ * (ε / 2)) ≤ σ * F u 0 at h
    nlinarith
  intro x hx
  exact (hmax hx).trans_lt (fq m hmb)
private theorem j55
    (C D : S1 → E2) {σ : Real} (hσ : σ ^ 2 = 1)
    (hC : ∀ q, 0 < σ * C q 0) (hD : ∀ q, σ * D q 0 < 0) :
    ¬ aOI C D := by
  rintro ⟨F, hF, lU⟩
  have fq (x : E2) (hx : x ∈ F '' sphere (0 : E2) 1) : σ * x 0 < 0 := by
    rw [hF] at hx
    obtain ⟨q, rfl⟩ := hx
    exact hD q
  let q : S1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hneg := zzH F hσ fq (C q)
    ((image_mono ball_subset_closedBall) (lU (mem_range_self q)))
  linarith [hC q]
private theorem qqb
    (C : S1 → E2) (hC : Qe C) (hne : ∀ q, C q 0 ≠ 0) :
    (∀ q, C q 0 < 0) ∨ (∀ q, 0 < C q 0) := by
  let : ConnectedSpace S1 := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (by simp [← Module.finrank_eq_rank, E2]) (0 : E2) zero_le_one)
  have hconn := isPreconnected_range hC
  have aqU := isPreconnected_iff_subset_of_disjoint_closed.mp hconn
    {x : E2 | x 0 ≤ 0} {x : E2 | 0 ≤ x 0}
    (isClosed_le (by fun_prop) continuous_const)
    (isClosed_le continuous_const (by fun_prop))
    (fun x _ => le_total (x 0) 0) (by
      rw [eq_empty_iff_forall_notMem]
      rintro x ⟨⟨q, rfl⟩, hle, hge⟩
      exact (hne q (le_antisymm hle hge)).elim)
  rcases aqU with hneg | hpos
  · exact Or.inl (fun q => lt_of_le_of_ne (hneg (mem_range_self q)) (hne q))
  · exact Or.inr (fun q => lt_of_le_of_ne (hpos (mem_range_self q)) (hne q).symm)
private theorem zzI
    {s : Real} (hs : 0 < s) (hsu : s < 1 / 4)
    (C : Fin 2 → S1 → E2) (hC : ∀ i, Qe (C i))
    (hcover : (⋃ i, range (C i)) =
      {x : E2 | Saddle.toE3 x (-1 - s) ∈ Saddle.shear '' sphere (0 : E3) 1}) :
    ¬ aOI (C 0) (C 1) ∧ ¬ aOI (C 1) (C 0) := by
  have oW (i : Fin 2) (q : S1) :
      (C i q 0) ^ 2 + (C i q 1) ^ 2 + (-1 - s + (C i q 0) ^ 2) ^ 2 = 1 := by
    have hm := hcover.subset (mem_iUnion_of_mem i (mem_range_self q))
    rw [Saddle.f27] at hm
    exact hm
  have hne (i : Fin 2) (q : S1) : C i q 0 ≠ 0 := by
    intro hz
    have hl := oW i q
    rw [hz] at hl
    nlinarith [sq_nonneg (C i q 1), sq_nonneg s]
  let X := Real.sqrt (1 / 2 + s)
  let Y := Real.sqrt (1 / 4 - s)
  have hX : 0 < X := Real.sqrt_pos.mpr (by linarith)
  have mqG : X ^ 2 = 1 / 2 + s := Real.sq_sqrt (by linarith)
  have mqH : Y ^ 2 = 1 / 4 - s := Real.sq_sqrt (by linarith)
  have hpoint (σ : Real) (hσ : σ ^ 2 = 1) :
      (WithLp.toLp 2 ![σ * X, Y] : E2) ∈ ⋃ i, range (C i) := by
    rw [hcover, Saddle.f27]
    change (σ * X) ^ 2 + Y ^ 2 + (-1 - s + (σ * X) ^ 2) ^ 2 = 1
    rw [mul_pow, hσ, one_mul, mqG, mqH]
    ring
  have zzJ : ¬ (∀ i q, C i q 0 < 0) := by
    intro h
    obtain ⟨i, q, hq⟩ := mem_iUnion.mp (hpoint 1 (by norm_num))
    have hneg := h i q
    rw [hq] at hneg
    change 1 * X < 0 at hneg
    linarith
  have zzK : ¬ (∀ i q, 0 < C i q 0) := by
    intro h
    obtain ⟨i, q, hq⟩ := mem_iUnion.mp (hpoint (-1) (by norm_num))
    have hpos := h i q
    rw [hq] at hpos
    change 0 < -1 * X at hpos
    linarith
  rcases qqb (C 0) (hC 0) (hne 0) with h0 | h0 <;>
    rcases qqb (C 1) (hC 1) (hne 1) with h1 | h1
  · exact (zzJ (by intro i; fin_cases i <;> assumption)).elim
  · exact ⟨j55 (C 0) (C 1) (σ := -1) (by norm_num)
      (fun q => by linarith [h0 q]) (fun q => by linarith [h1 q]),
      j55 (C 1) (C 0) (σ := 1) (by norm_num)
        (fun q => by simpa using h1 q) (fun q => by simpa using h0 q)⟩
  · exact ⟨j55 (C 0) (C 1) (σ := 1) (by norm_num)
      (fun q => by simpa using h0 q) (fun q => by simpa using h1 q),
      j55 (C 1) (C 0) (σ := -1) (by norm_num)
        (fun q => by linarith [h1 q]) (fun q => by linarith [h0 q])⟩
  · exact (zzK (by intro i; fin_cases i <;> assumption)).elim
private theorem fqZ (x : E2) (z : Real) :
    Saddle.toE2 (Saddle.toE3 x z) = x := by
  ext i
  fin_cases i <;> rfl
private theorem de2 {y : E3} {z : Real} (hy : y 2 = z) :
    Saddle.toE3 (Saddle.toE2 y) z = y := by
  ext i
  fin_cases i <;> simp [Saddle.toE2, Saddle.toE3, hy]
private theorem c8A : ContDiff Real ∞ Saddle.toE2 := by
  apply (contDiff_piLp 2).mpr
  intro i
  fin_cases i
  · exact (EuclideanSpace.proj (𝕜 := Real) (0 : Fin 3)).contDiff
  · exact (EuclideanSpace.proj (𝕜 := Real) (1 : Fin 3)).contDiff
private theorem ezK (z : Real) : ContDiff Real ∞ (fun x => Saddle.toE3 x z) := by
  apply (contDiff_piLp 2).mpr
  intro i
  fin_cases i
  · exact (EuclideanSpace.proj (𝕜 := Real) (0 : Fin 2)).contDiff
  · exact (EuclideanSpace.proj (𝕜 := Real) (1 : Fin 2)).contDiff
  · exact contDiff_const
private theorem zzL
    (G : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    {c scale : Real} (jg : 0 < scale)
    (ju : ∀ y, G y 2 = c + scale * (y 2 + 1)) (a : Real) :
    ∃ F : Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞,
      ∀ x, Saddle.toE3 (F x) (c + scale * (a + 1)) = G (Saddle.toE3 x a) := by
  let b := c + scale * (a + 1)
  let f : E2 → E2 := fun x => Saddle.toE2 (G (Saddle.toE3 x a))
  let g : E2 → E2 := fun x => Saddle.toE2 (G.symm (Saddle.toE3 x b))
  have bJQ (x : E2) : G (Saddle.toE3 x a) 2 = b := ju _
  have b7m (x : E2) : G.symm (Saddle.toE3 x b) 2 = a := by
    have he := ju (G.symm (Saddle.toE3 x b))
    rw [G.apply_symm_apply] at he
    change c + scale * (a + 1) = c + scale * (G.symm (Saddle.toE3 x b) 2 + 1) at he
    nlinarith
  let F : Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞ :=
    { toEquiv :=
        { toFun := f
          invFun := g
          left_inv := by
            intro x
            dsimp [f, g]
            rw [de2 (bJQ x), G.symm_apply_apply, fqZ]
          right_inv := by
            intro x
            dsimp [f, g]
            rw [de2 (b7m x), G.apply_symm_apply, fqZ] }
      contMDiff_toFun :=
        (c8A.comp (G.contDiff.comp (ezK a))).contMDiff
      contMDiff_invFun :=
        (c8A.comp (G.symm.contDiff.comp (ezK b))).contMDiff }
  exact ⟨F, fun x => de2 (bJQ x)⟩
private theorem iHy
    (Q : Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞) {C D : S1 → E2}
    (h : aOI C D) : aOI (Q ∘ C) (Q ∘ D) := by
  obtain ⟨F, hF, hin⟩ := h
  refine ⟨F.trans Q, ?_, ?_⟩
  · change (Q ∘ F) '' sphere (0 : E2) 1 = range (Q ∘ D)
    rw [image_comp, hF, range_comp]
  · rintro x ⟨q, rfl⟩
    obtain ⟨u, hu, he⟩ := hin (mem_range_self q)
    exact ⟨u, hu, congrArg Q he⟩
variable {f : S2 → E3} {M : ama f} {g : S2 → E3}
  {P : amr (M.v : E3) (fun q => M.D (f q)) g}
  {p : S2} {e : Qa E2 S2}
private theorem zzM
    (d : alJ M P p e) (oq : d.model = Saddle.shear)
    (zF : ∀ x ∈ e.source, inner Real (M.v : E3) (g (e x)) =
      inner Real (M.v : E3) (g p) - x 0 ^ 2 + x 1 ^ 2)
    {t : Real} (ht : 0 < t) (htu : t < d.scale / 4)
    (C : Fin 2 → S1 → E2) (hC : ∀ i, Qe (C i))
    (hcover : (⋃ i, range (C i)) = d.B (inner Real (M.v : E3) (g p) - t)) :
    ¬ aOI (C 0) (C 1) ∧ ¬ aOI (C 1) (C 0) := by
  let c := inner Real (M.v : E3) (g p)
  let s := t / d.scale
  let G := d.transport.trans d.flatten
  have hs : 0 < s := div_pos ht d.iO
  have hsu : s < 1 / 4 := (div_lt_iff₀ d.iO).mpr (by linarith)
  have hcenter := fq0 d oq zF
  have hh : d.model (d.ap8 0) 2 = -1 := by
    rw [oq, hcenter]
    exact Saddle.dWh
  have hG (y : E3) : G y 2 = c + d.scale * (y 2 + 1) := by
    change d.frame (d.D (d.transport y)) 2 = _
    rw [d.bjF, d.brz, d.bUz, hh]
    simp only [sub_neg_eq_add]
    rfl
  obtain ⟨F, hF⟩ := zzL G d.iO hG (-1 - s)
  have hb : c + d.scale * (-1 - s + 1) = c - t := by
    dsimp [s]
    field_simp [d.iO.ne']
    ring
  rw [hb] at hF
  have ag1 : d.flatten '' (d.aa7 '' sphere (0 : E3) 1) =
      G '' (Saddle.shear '' sphere (0 : E3) 1) := by
    simp only [image_image]
    congr 1
    funext x
    change d.flatten (d.transport (d.model x)) = d.flatten (d.transport (Saddle.shear x))
    rw [oq]
  have hmem (x : E2) : F x ∈ d.B (c - t) ↔
      Saddle.toE3 x (-1 - s) ∈ Saddle.shear '' sphere (0 : E3) 1 := by
    change Saddle.toE3 (F x) (c - t) ∈ d.flatten '' (d.aa7 '' sphere (0 : E3) 1) ↔ _
    rw [hF, ag1]
    exact G.injective.mem_set_image
  let U : Fin 2 → S1 → E2 := fun i => F.symm ∘ C i
  have hU (i : Fin 2) : Qe (U i) := F.symm.continuous.comp (hC i)
  have hUcover : (⋃ i, range (U i)) =
      {x : E2 | Saddle.toE3 x (-1 - s) ∈ Saddle.shear '' sphere (0 : E3) 1} := by
    ext x
    simp only [mem_ofPred_eq]
    rw [← hmem]
    constructor
    · intro hx
      obtain ⟨i, q, rfl⟩ := mem_iUnion.mp hx
      rw [show F (U i q) = C i q from F.apply_symm_apply _]
      exact hcover.subset (mem_iUnion_of_mem i (mem_range_self q))
    · intro hx
      obtain ⟨i, q, hq⟩ := mem_iUnion.mp (hcover.superset hx)
      exact mem_iUnion.mpr ⟨i, q, by change F.symm (C i q) = x; rw [hq, F.symm_apply_apply]⟩
  obtain ⟨h01, h10⟩ := zzI hs hsu U hU hUcover
  exact ⟨fun h => h01 (iHy F.symm h),
    fun h => h10 (iHy F.symm h)⟩
theorem zzN
    (d : alJ M P p e) (oq : d.model = Saddle.shear)
    (zF : ∀ x ∈ e.source, inner Real (M.v : E3) (g (e x)) =
      inner Real (M.v : E3) (g p) - x 0 ^ 2 + x 1 ^ 2) :
    ∃ r δ : Real, 0 < r ∧ agC r ⊆ e.source ∧
      0 < δ ∧ δ < d.eta ∧ δ < r ^ 2 ∧
      ∀ t ∈ Ioc (0 : Real) δ,
        ∃ C : Fin 2 → S1 → E2,
          (∀ i, _root_.Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (C i)) ∧
          Injective (fun x : Fin 2 × S1 => C x.1 x.2) ∧
          (⋃ i, range (C i)) = d.B (inner Real (M.v : E3) (g p) - t) ∧
          (∀ i s, s ∈ Icc (-aFW r t) (aFW r t) →
            Saddle.toE2 (d.flatten (g (e (aUW t i s)))) ∈ range (C i)) ∧
          ¬ aOI (C 0) (C 1) ∧ ¬ aOI (C 1) (C 0) := by
  obtain ⟨r, δ₀, hr, hrs, hδ₀, hη, hrδ, hpair⟩ :=
    mqI d zF
  let δ := min δ₀ (d.scale / 8)
  have hδ : 0 < δ := lt_min hδ₀ (div_pos d.iO (by norm_num))
  have cX6 : δ ≤ δ₀ := min_le_left _ _
  refine ⟨r, δ, hr, hrs, hδ, cX6.trans_lt hη, cX6.trans_lt hrδ, ?_⟩
  intro t ht
  obtain ⟨C, hC, hi, hc, hm⟩ := hpair t ⟨ht.1, ht.2.trans cX6⟩
  refine ⟨C, hC, hi, hc, hm, ?_⟩
  apply zzM d oq zF ht.1
    (lt_of_le_of_lt (ht.2.trans (min_le_right _ _)) (by linarith [d.iO])) C
    (fun i => (hC i).contMDiff.continuous) hc
end Poincare.Manifold.kG.akl.Terminal
end
end
section
open Set Metric Geometry
namespace PoincareMT.aY
theorem iL9
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X (Fin 3 → ℝ)}
    {R U : Set X} {j : (Fin 2 → ℝ) → X}
    (hR : Qc R) (he : j3 e R)
    (hj : e5 e j (closedBall 0 1))
    (hemb : Topology.IsEmbedding (fun z : closedBall (0 : Fin 2 → ℝ) 1 => j z))
    (hDR : MapsTo j (closedBall 0 1) R)
    (kZ : ∀ z : closedBall (0 : Fin 2 → ℝ) 1, j z ∈ frontier R ↔
      (z : Fin 2 → ℝ) ∈ sphere 0 1)
    (hU : IsOpen U) (hDU : j '' closedBall 0 1 ⊆ U) :
    ∃ P : uY e R j,
      MapsTo P.map (closedBall 0 1 ×ˢ Icc (-1 : ℝ) 1) U ∧
      IsOpen ((Subtype.val : R → X) ⁻¹' P.acw) ∧
      j3 e P.vY ∧ Qc P.vY ∧
      interior P.vY = interior R \ P.wR ∧
      frontier P.vY = (frontier R \ P.acw) ∪ P.agy ∧
      P.wR ∩ P.vY = P.agy ∧
      P.wR ∪ P.vY = R ∧ (interior P.vY).Nonempty ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        IsOpen ((Subtype.val : R → X) ⁻¹'
          (P.map '' (closedBall 0 1 ×ˢ Ioo (-ε) ε))) ∧
        IsOpen ((Subtype.val : frontier R → X) ⁻¹'
          (P.map '' (sphere 0 1 ×ˢ Ioo (-ε) ε))) := by
  obtain ⟨P, cQ, aMH⟩ :=
    f7m hR he hj hemb hDR kZ hU hDU
  have hopen : IsOpen ((Subtype.val : R → X) ⁻¹' P.acw) :=
    (aMH (1 / 2) (by norm_num) (by norm_num)).1
  obtain ⟨hc, hi, hf, ho, hu, hn⟩ := P.a9y hR hopen
  exact ⟨P, cQ, hopen, P.efY hR he hopen,
    hc, hi, hf, ho, hu, hn, aMH⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
open PoincareMT.aY.dO PoincareMT.aY.dO.afx
namespace Geometry.aaU
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "A" => (V1 × V2)
local notation "Rim" => Set.prod (sphere (0 : V1) 1) (sphere (0 : V2) 1)
variable {M ι : Type*} [Qb M]
  {e : ι → Qa M V3} {S : SimplicialComplex ℝ A}
  {f : A → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C}
theorem Step.abdl (step : Step s t)
    {R : Set M} (he : PoincareMT.aY.j3 e R)
    (hS : S.space = afx.source) (hSf : S.faces.Finite)
    {j : A → t.Carrier} (hj : e5 t.charts j S.space)
    (hji : IsEmbedding (fun x : S.space ↦ j x))
    (hjR : MapsTo j S.space (t.projection ⁻¹' R))
    (kZ : ∀ x ∈ S.space, j x ∈ frontier (t.projection ⁻¹' R) ↔ x ∈ Rim)
    (ae5 : ∀ (b : Bool) (u : sphere (0 : V2) 1),
      j (endpoint b, u) = t.aRB hS b u)
    (hinj : ∀ b : Bool, Function.Injective
      (fun u : sphere (0 : V2) 1 ↦ f (endpoint b, u)))
    (hdis : Disjoint (range (fun u : sphere (0 : V2) 1 ↦ f (endpoint false, u)))
      (range (fun u : sphere (0 : V2) 1 ↦ f (endpoint true, u)))) :
    ∃ g : A → t.Carrier,
      e5 t.charts g S.space ∧
      IsEmbedding (fun x : S.space ↦ g x) ∧
      MapsTo g S.space (t.projection ⁻¹' R) ∧
      (∀ x ∈ S.space, g x ∈ frontier (t.projection ⁻¹' R) ↔ x ∈ Rim) ∧
      EqOn g j Rim ∧
      (∀ (b : Bool) (u : sphere (0 : V2) 1), g (endpoint b, u) = t.aRB hS b u) ∧
      let p := (step.projection ∘ step.inclusion) ∘ g
      e5 s.charts p S.space ∧ IsLocallyInjective (fun x : S.space ↦ p x) ∧
      MapsTo p S.space (s.projection ⁻¹' R) ∧
      (∀ x ∈ S.space, p x ∈ frontier (s.projection ⁻¹' R) ↔ x ∈ Rim) ∧
      (∀ (b : Bool) (u : sphere (0 : V2) 1), p (endpoint b, u) = s.aRB hS b u) ∧
      (∀ x y : S.space, x ≠ y → p x = p y →
        Nonempty (b3w s.charts (step.projection ∘ step.inclusion)
          g S.space (s.projection ⁻¹' R) x y)) ∧
      (∀ x ∈ S.space, ∀ y ∈ S.space, ∀ z ∈ S.space,
        x ≠ y → x ≠ z → p x = p y → p x = p z → y = z) ∧
      ∃ (L : SimplicialComplex ℝ (A × A)) (G : SimplicialComplex ℝ A),
        L.faces.Finite ∧ G.faces.Finite ∧
        L.space = {z | z.1 ∈ S.space ∧ z.2 ∈ S.space ∧ p z.1 = p z.2 ∧ z.1 ≠ z.2} ∧
        G.space = Prod.fst '' L.space ∧ G.space = aac p S.space ∧
        IsCompact G.space ∧ G.space ⊆ S.space ∧ Disjoint G.space Rim ∧
        ∃ (O : Set s.Carrier) (δ : ℝ), IsOpen O ∧ p '' Rim ⊆ O ∧ 0 < δ ∧
          cthickening δ Rim ⊆ G.spaceᶜ ∧
          S.space ∩ p ⁻¹' O = S.space \ G.space ∧
          ∀ x ∈ S.space, x ∈ cthickening δ Rim →
            ∀ y ∈ S.space, p x = p y → x = y := by
  classical
  obtain ⟨D, _, _, _, _⟩ := step.abeU
    he hS hSf hj hji hjR kZ ae5 hinj hdis
  have hcard : ∀ q ∈ S.faces, q.card ≤ 3 := fun q hq ↦ q7i S hS hq
  obtain ⟨F⟩ := D.abe2 hSf hS hcard
  let g := F.composite 1 ∘ D.endpoint
  obtain ⟨hg, hgi, hgR, aQQ, hgb⟩ := F.mV7 hSf
  have iTB (b : Bool) (u : sphere (0 : V2) 1) :
      g (endpoint b, u) = t.aRB hS b u :=
    (hgb ⟨aOb b, u.property⟩).trans (ae5 b u)
  let p := (step.projection ∘ step.inclusion) ∘ g
  obtain ⟨hp, hlocal, L, G, hL, hG, hLs, hGL, hGs, hGc, hGS⟩ :=
    step.kj3 S hSf hg hgi
  have oL : EqOn (t.projection ∘ g) f Rim := by
    rintro ⟨x, u⟩ ⟨hx, hu⟩
    obtain ⟨b, rfl⟩ := (ehS x).mp hx
    change t.projection (g (endpoint b, u)) = _
    rw [iTB b ⟨u, hu⟩, t.e2L hS]
  have lW : InjOn (t.projection ∘ g) Rim := by
    intro x hx y hy hxy
    apply q7h f hinj hdis hx hy
    rw [← oL hx, ← oL hy]
    exact hxy
  have abe3 : Rim ⊆ S.space := by
    rintro ⟨x, u⟩ ⟨hx, hu⟩
    exact hS.symm.subset ⟨sphere_subset_closedBall hx, hu⟩
  obtain ⟨G', O, δ, _, dJo, _, _, aKY, hO, hRO, hδ, ad6, hpre, _, af9⟩ :=
    step.mV3 S hSf hg hgi Rim
      ((isCompact_sphere (0 : V1) 1).prod (isCompact_sphere (0 : V2) 1))
      abe3 R aQQ lW
  have hGG : G'.space = G.space := dJo.trans hGs.symm
  refine ⟨g, hg, hgi, hgR, aQQ, hgb, iTB, hp, hlocal, ?_, ?_, ?_, ?_, ?_,
    L, G, hL, hG, hLs, hGL, hGs, hGc, hGS, hGG ▸ aKY,
    O, δ, hO, hRO, hδ, hGG ▸ ad6, hGG ▸ hpre, af9⟩
  · intro x hx
    have h := hgR hx
    change t.projection (g x) ∈ R at h
    change s.projection (step.projection (step.inclusion (g x))) ∈ R
    rwa [← step.bKi]
  · intro x hx
    have h := aQQ x hx
    rw [step.frontier_preimage R] at h
    exact h
  · intro b u
    change step.projection (step.inclusion (g (endpoint b, u))) = _
    rw [iTB]
    exact step.source_eq _ (hS.symm.subset
      ⟨sphere_subset_closedBall (aOb b), u.property⟩)
  · intro x y hxy hpair
    exact F.mV8 hcard x y hxy hpair
  · intro x hx y hy z hz hxy hxz hpy hpz
    exact step.q7j
      (fun a ha b hb hab ↦ congrArg Subtype.val
        (hgi.injective (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) hab))
      hx hy hz hxy hxz hpy hpz
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ Topology
open _root_.dO
namespace PoincareMT.aY.dO.afx
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Q" => sphere (0 : V2) 1
local notation "Cyl" => Set.prod Q (Icc (-1 : ℝ) 1)
local notation "Circle" => AddCircle (4 * (8 : ℝ))
local notation "Ann" => m9 8 1
variable (L : Submodule ℤ V2) {α : Type*}
  {e : α → Qa (lY (Fin 1) (Fin 2) L) V3}
  {h : Qa (V1 × V2) V3}
  (retained : aQR (Fin 1) (Fin 2) L e h)
  {S : SimplicialComplex ℝ (V1 × V2)}
  {f : (V1 × V2) → aIU L retained}
  {r : aIU L retained → ℝ} {C : Set (aIU L retained)}
  (s : Geometry.aaU.Stage (fun _ : Unit ↦
    TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe
      (aIU L retained) (b7R L retained)) S f r C)
theorem abcK
    (hS : S.space = source)
    (ae5 : ∀ x ∈ sphere (0 : V1) 1 ×ˢ Q, (f x : V3) = h (coordinates x))
    (period : Circle ≃ₜ Q) {R : Set s.Carrier}
    (f₀ : P2 → s.Carrier) (hf₀ : e5 s.charts f₀ Ann)
    (hfR : MapsTo f₀ Ann R)
    (aBq : ∀ x ∈ Ann, f₀ x ∈ frontier R ↔ depth 8 x = -1 ∨ depth 8 x = 1)
    (oL : ∀ b z, f₀ (ab3 b z) = s.aRB hS b (period z))
    (M : Annuli.asJ f₀ Ann)
    (hinterior : MapsTo f₀ (aac f₀ Ann) (interior R))
    (mD : ∀ x ∈ Ann, ∀ y ∈ Ann, x ≠ y → f₀ x = f₀ y →
      Nonempty (Annuli.arZ s.charts f₀ Ann R x y))
    {l d : ℝ} (hd : 0 < d) (oT : 4 * d < l)
    (A : Fin 2 → Set P2) (B : ∀ k, azb l d (A k)) (j : Fin 2)
    (hA : ∀ k, A k ⊆ {p : P2 | -1 < depth 8 p ∧ depth 8 p < 1})
    (aZe : aeD 8 1 ⊆ (B j.rev).outer.inside)
    (aF5 : closure (B j.rev).outer.inside ⊆ (B j).inner.inside)
    (i : Fin 2 → M.Index)
    (agG : ∀ k, (fun p : m9 l d ↦ ((B k).chart p : P2)) ''
      {p | depth l p = 0} = M.pieces (i k))
    (htrace : ∀ k x, x ∈ A k → x ∈ aac f₀ Ann → x ∈ M.pieces (i k))
    (τ : (P2 × ℝ) → s.Carrier) (hτ : e5 s.charts τ (aeU l d))
    (hτR : MapsTo τ (aeU l d) (interior R))
    (abD : ∀ z ∈ aeU l d, ∀ w ∈ aeU l d,
      τ z = τ w ↔ z.1 = w.1 ∧
        (z.2 : Qf (4 * l)) = (w.2 : Qf (4 * l)))
    (hvalue : ∀ (k : Fin 2) (t : ℝ) (_ht : t ∈ Icc 0 (4 * l)) (u : Icc (-d) d),
      f₀ ((B k).chart ⟨aen l (by linarith) ((t : Qf (4 * l)), u),
        ax1 hd oT _ u⟩) = τ (a05 k u, t))
    (hpre : ∀ x ∈ Ann, f₀ x ∈ τ '' aeU l d ↔ x ∈ A j ∪ A j.rev) :
    ∃ G : P2 → s.Carrier,
      e5 s.charts G Ann ∧ MapsTo G Ann R ∧
      (∀ x ∈ Ann, G x ∈ frontier R ↔ depth 8 x = -1 ∨ depth 8 x = 1) ∧
      (∀ b z, G (ab3 b z) = s.aRB hS b (period z)) ∧
      IsLocallyInjective (fun x : Ann ↦ G x) ∧
      Qc (aac G Ann) ∧
      MapsTo G (aac G Ann) (interior R) ∧
      (∀ x ∈ Ann, ∀ y ∈ Ann, x ≠ y → G x = G y →
        Nonempty (Annuli.arZ s.charts G Ann R x y)) ∧
      (∀ x ∈ Ann, ∀ y ∈ Ann, ∀ z ∈ Ann,
        x ≠ y → x ≠ z → G x = G y → G x = G z → y = z) ∧
      Nonempty (Annuli.asJ G Ann) ∧
      Nat.card (ConnectedComponents (aac G Ann)) <
        Nat.card (ConnectedComponents (aac f₀ Ann)) := by
  obtain ⟨D⟩ := Annuli.q5H s.charts B j s.compatible
    hd oT (b := d / 2) (by linarith) (by linarith) (L := 8) (d := 1)
    (by norm_num) (by norm_num) hA aZe aF5 f₀ hf₀ τ hτ abD hvalue hpre
  obtain ⟨H, G, hH, hG, hGv, f9g, _, a15, hcount, kZ⟩ :=
    abcL L retained s hS ae5 period D hA
      aZe oL
  have ahb : ∀ k (p : m9 l d),
      ((B k).chart p : P2) ∈ aac f₀ Ann → depth l p = 0 := by
    intro k p hp
    obtain ⟨q, hq, heq⟩ := (agG k).symm.subset
      (htrace k ((B k).chart p) ((B k).chart p).property hp)
    exact ((B k).chart.injective (Subtype.ext heq)) ▸ hq
  obtain ⟨c₀, c, U, W, H₁, _, _, _, hci, hcc, _, gUM, duh, iS1, iS2,
    hUK, hWS, hU, hW, _, bNs, _, hnew⟩ :=
      D.q5L H hH hGv hd aF5 ahb
  let iS3 := (aeD 8 (-1) \ (B j).outer.inside) ∪
    (closure (B j.rev).inner.inside \ interior (aeD 8 1))
  have mUg : IsClosed iS3 :=
    (D.iSY.choose_spec.1.isCompact.union D.iSZ.choose_spec.1.isCompact).isClosed
  have iS4 : iS3 ⊆ Ann := union_subset D.e2P D.e2Q
  obtain ⟨K, hK, hKS, _⟩ := hH.choose_spec.1
  have aq5 : Qc Ann := hKS ▸ K.adC hK
  let p : aac f₀ Ann → aac f₀ Ann := fun x ↦
    ⟨M.ae4 ⟨x, M.space.symm.subset x.property⟩,
      M.space.subset (M.ae4 ⟨x, M.space.symm.subset x.property⟩).property⟩
  have hp : Qe p := (continuous_subtype_val.comp
    (M.ae4.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _
  have bGc (x) : f₀ (p x) = f₀ x := M.value ⟨x, M.space.symm.subset x.property⟩
  have c5r (x) : (p x : P2) ≠ x := M.free ⟨x, M.space.symm.subset x.property⟩
  have bFW (x : aac f₀ Ann) (y : P2) (hy : y ∈ Ann)
      (heq : f₀ x = f₀ y) (hne : (x : P2) ≠ y) : y = (p x : P2) :=
    M.unique ⟨x, M.space.symm.subset x.property⟩ y hy hne heq
  have hcompact : Qc (aac f₀ Ann) :=
    M.space ▸ M.graph.adC M.finite
  obtain ⟨hGc, b4Q, e2V, iS5, e8R, clx⟩ :=
    Annuli.iSL iS4 mUg aq5 aq5 hcompact
      p hp bGc c5r bFW hinterior mD c hci hcc duh iS1 iS2
      (hUK.trans iS4) hWS hU hW hf₀.continuousOn hG.continuousOn H₁ bNs hnew
  have eMV : MapsTo G Ann R := by
    intro x hx
    have him := D.image.subset (a15.subset ⟨x, hx, rfl⟩)
    rcases him with (⟨y, hy, heq⟩ | ⟨y, hy, heq⟩) | ⟨y, hy, heq⟩
    · exact heq ▸ hfR (D.e2P hy)
    · obtain ⟨z, hz, hzv⟩ := D.kjo ⟨y, hy, rfl⟩
      rw [← heq, ← hzv]
      exact interior_subset (hτR hz)
    · exact heq ▸ hfR (D.e2Q hy)
  have a4U : Disjoint (τ '' aeU l d) (frontier R) := by
    apply disjoint_left.mpr
    rintro x ⟨z, hz, rfl⟩ hx
    exact disjoint_left.mp disjoint_interior_frontier (hτR hz) hx
  have hnext : Nonempty (Annuli.asJ G Ann) := by
    rw [← hKS]
    exact Annuli.e2T s.compatible K hK
      (by simpa only [hKS] using hG) (by simpa only [hKS] using eMV)
      (by simpa only [hKS] using b4Q) (by simpa only [hKS] using e2V)
      (by simpa only [hKS] using e8R) (by simpa only [hKS] using iS5)
  exact ⟨G, hG, eMV, fun x hx ↦ kZ (frontier R) aBq a4U ⟨x, hx⟩,
    f9g, clx, hGc, e2V, e8R, iS5, hnext,
    hcount.trans_lt (D.q5f M i hd aF5 agG htrace)⟩
end PoincareMT.aY.dO.afx
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology Geometry.SimplicialComplex
namespace PoincareMT.aY.dO.Annuli
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
open Classical in
theorem anD.f9o
    {E X ι : Type*} [Qd E] [Qg ℝ E]
    [FiniteDimensional ℝ E] [Qb X] {S : Set E}
    {e : ι → Qa X V3} {f : E → X} {R : Set X}
    {old : asJ f S} {i : old.Index}
    (D : anD (e := e) (R := R) old i) [Fintype D.complex.faces]
    (s : Finset (D.sample → ℝ × V3)) (hs : s ∈ D.axis.faces) (hcard : s.card = 2)
    (v : D.sample → ℝ × V3) (hvs : v ∈ s) :
    (D.complex.m6 s).space ⊆
      ((D.complex.m6 {v}).link v).space := by
  classical
  have hstrict : ({v} : Finset (D.sample → ℝ × V3)) ⊂ s := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.singleton_subset_iff.mpr hvs, ?_⟩
    intro he
    have hc := congrArg Finset.card he
    simp [hcard] at hc
  simpa only [Finset.centroid_singleton, id_eq] using
    zV (D.complex.eg9
      (D.aKw (D.axis.ala hs hvs)) hstrict)
open Classical in
theorem anD.iTi
    {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] {S : Set E}
    {e : ι → OpenPartialHomeomorph X V3} {f : E → X} {R : Set X}
    {old : asJ f S} {i : old.Index}
    (D : anD (e := e) (R := R) old i) [Fintype D.complex.faces]
    (lP : D.core ⊆ interior R)
    (s : Finset (D.sample → ℝ × V3)) (hs : s ∈ D.axis.faces) (hcard : s.card = 2)
    (v : D.sample → ℝ × V3) (hvs : v ∈ s)
    {x y : E} (C : arZ e f S R x y)
    (hC : MapsTo (fun z ↦ (D.inverse z : X)) (D.complex.jZ v).space C.chart.source)
    (n8 : (D.complex.jZ v).n9 (fun z ↦ C.chart (D.inverse z)))
    (mJ : ∀ z ∈ (D.complex.jZ v).space,
      z ∈ D.axis.space ↔ (D.inverse z : X) ∈ R ∧
        C.chart (D.inverse z) 0 = 0 ∧ C.chart (D.inverse z) 1 = 0)
    (aer : ∀ j : Fin 2,
      ((D.complex.jZ v).ayT
        {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0}).space =
      (D.complex.jZ v).space ∩
        {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0})
    (signs : Fin 2 → Bool) :
    let K := D.complex.m6 s
    let Q := {z | z ∈ K.space ∧ ∀ j : Fin 2,
      ax3.side (signs j) (C.chart (D.inverse z) j.castSucc)}
    let U := (Q ∩ {z | C.chart (D.inverse z) 0 = 0}) ∪
      (Q ∩ {z | C.chart (D.inverse z) 1 = 0})
    let O := Q ∩ (K.link (s.centroid ℝ id)).space
    ∃ a b, a ≠ b ∧ c8 P2 Q (O ∪ U) ∧
      c8 ℝ U {a, b} ∧ c8 ℝ O {a, b} ∧ U ∩ O = {a, b} ∧
      Q ⊆ (D.complex.m6 {v}).space ∧
      Q ⊆ ((D.complex.m6 {v}).link v).space := by
  classical
  obtain ⟨x0, y0, C0, J, hC0, _, _, hJ, lW, jU, _, aEF⟩ :=
    D.iTk lP s hs hcard v hvs
  have hfin : D.aJU.fintype = (inferInstance : Fintype D.complex.faces) :=
    Subsingleton.elim _ _
  rw [hfin] at hJ lW
  have e24 (j : Fin 2) (b : Bool) : ∃ t : Finset (D.sample → ℝ × V3),
      t ∈ D.complex.faces ∧ s ⊆ t ∧ t.card = 3 ∧ J.endpoint j b = t.centroid ℝ id := by
    obtain ⟨t, ht, hst, htc, he⟩ := aEF j b
    exact ⟨t, ht.1.1, hst, htc, he⟩
  obtain ⟨swap, eta, hzero, _, kH⟩ := D.iTl lP s hs hcard
    v v hvs hvs C0 C hC0 hC n8 mJ aer J hJ jU e24
  have ad5 := J.q57
    (fun j z => C.chart (D.inverse z) j.castSucc) swap eta signs hzero kH
  dsimp only at ad5 ⊢
  rw [hJ, lW] at ad5
  obtain ⟨a, b, hab, hQ, hU, hO, hUO⟩ := ad5
  refine ⟨a, b, hab, hQ, hU, hO, hUO, ?_, ?_⟩
  · exact fun _ hz => zV (D.complex.a04
      (Finset.singleton_subset_iff.mpr hvs)) hz.1
  · exact fun _ hz => D.f9o s hs hcard v hvs hz.1
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology Geometry.SimplicialComplex
namespace PoincareMT.aY.dO.Annuli
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
open Classical in
theorem anD.mUr
    {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] {S : Set E}
    {e : ι → OpenPartialHomeomorph X V3} {f : E → X} {R : Set X}
    {old : asJ f S} {i : old.Index}
    (D : anD (e := e) (R := R) old i) (lP : D.core ⊆ interior R) :
    letI : Fintype D.complex.faces := D.aJU.fintype
    ∃ (x y : D.axis.vertices → E) (C : ∀ v, arZ e f S R (x v) (y v)),
      (∀ v : D.axis.vertices, MapsTo (fun z ↦ (D.inverse z : X)) (D.complex.jZ v).space
        (C v).chart.source) ∧
      (∀ v : D.axis.vertices,
        (D.complex.jZ v).n9 (fun z ↦ (C v).chart (D.inverse z))) ∧
      (∀ (v : D.axis.vertices) z, z ∈ (D.complex.jZ v).space →
        (z ∈ D.axis.space ↔ (D.inverse z : X) ∈ R ∧
          (C v).chart (D.inverse z) 0 = 0 ∧ (C v).chart (D.inverse z) 1 = 0)) ∧
      (∀ (v : D.axis.vertices) (j : Fin 2),
        ((D.complex.jZ v).ayT
          {z | (D.inverse z : X) ∈ R ∧ (C v).chart (D.inverse z) j.castSucc = 0}).space =
        (D.complex.jZ v).space ∩
          {z | (D.inverse z : X) ∈ R ∧ (C v).chart (D.inverse z) j.castSucc = 0}) ∧
      ∀ s ∈ D.axis.faces, s.card = 2 →
        ∃ G : oN ≃ₜ (D.complex.m6 s).space,
          G.f8 ∧
          (G ⟨(0, 0), mem_iUnion.mpr ⟨false, mem_iUnion.mpr ⟨false, dJa⟩⟩⟩ :
            D.sample → ℝ × V3) = s.centroid ℝ id ∧
          (∀ j b, ∃ t : Finset (D.sample → ℝ × V3),
            t ∈ D.complex.faces ∧ s ⊆ t ∧ t.card = 3 ∧
              (G ⟨aoj j b,
                axu j b (right_mem_segment ℝ _ _)⟩ :
                  D.sample → ℝ × V3) = t.centroid ℝ id) ∧
          ∀ v : D.axis.vertices, (v : D.sample → ℝ × V3) ∈ s →
            ∃ a : anl,
              (a.symm.diamond.trans G).f8 ∧
              ∀ j b (z : oN),
                ax3.side b (anl.coordinate j z) ↔
                  ax3.side b
                    ((C v).chart (D.inverse (G (a.symm.diamond z))) j.castSucc) := by
  classical
  let : Fintype D.complex.faces := D.aJU.fintype
  obtain ⟨x, y, C, hC, n8, mJ, aer, hJ⟩ := D.mU4 lP
  refine ⟨x, y, C, hC, n8, mJ, aer, ?_⟩
  intro s hs hcard
  obtain ⟨J, hJs, _, hcenter, aEF, hinc⟩ := hJ s hs hcard
  obtain ⟨G, hG, kH, _, hGc, hGe⟩ := J.q6i
  let G' := G.trans (Homeomorph.setCongr hJs)
  have hG' : G'.f8 := by
    obtain ⟨g, hg, hgv⟩ := hG
    exact ⟨g, hg, hgv⟩
  refine ⟨G', hG', hGc.trans hcenter, ?_, ?_⟩
  · intro j b
    obtain ⟨t, ht, hst, htc, he⟩ := aEF j b
    exact ⟨t, ht, hst, htc, (hGe j b).trans he⟩
  · intro v hv
    obtain ⟨swap, eta, _, adx⟩ := hinc v hv
    let a : anl := ⟨swap, eta⟩
    refine ⟨a, (a.symm.iTa hG').trans hG', ?_⟩
    exact J.q6j G kH a
      (fun j z ↦ (C v).chart (D.inverse z) j.castSucc) adx
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology Geometry.SimplicialComplex
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
open Classical in
theorem anD.mUE
    {X ι : Type*} [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
    {old : anM e f R} {i : old.Index}
    (D : anD old i) [Fintype D.complex.faces]
    (lP : D.core ⊆ interior R)
    (v : D.sample → ℝ × V3) (hv : v ∈ D.axis.vertices)
    (s : Bool → Finset (D.sample → ℝ × V3)) (hs : ∀ j, s j ∈ D.axis.faces)
    (hcard : ∀ j, (s j).card = 2) (hvs : ∀ j, v ∈ s j)
    (alO : s false ≠ s true) :
    let V := D.complex.m6 {v}
    let Z := V.space ∩ D.axis.space
    Z ∩ (V.link v).space = {(s false).centroid ℝ id, (s true).centroid ℝ id} ∧
      (s false).centroid ℝ id ≠ (s true).centroid ℝ id ∧
      c8 ℝ Z {(s false).centroid ℝ id, (s true).centroid ℝ id} ∧
      ∃ z : Icc (0 : ℝ) 1 ≃ₜ Z, z.f8 ∧
        (z ⟨0, le_rfl, zero_le_one⟩ : D.sample → ℝ × V3) = (s false).centroid ℝ id ∧
        (z ⟨1, zero_le_one, le_rfl⟩ : D.sample → ℝ × V3) = (s true).centroid ℝ id := by
  classical
  let V := D.complex.m6 {v}
  let Z := V.space ∩ D.axis.space
  let J := fun j ↦ (D.complex.m6 (s j)).space
  let center := fun j ↦ (s j).centroid ℝ id
  obtain ⟨x, y, C, hC, n8, mJ, _⟩ := D.f9m v hv
  have hZ := (D.f9n lP v hv C hC n8 mJ).1
  change c8 ℝ Z (Z ∩ (V.link v).space) at hZ
  have hJV (j : Bool) : J j ⊆ V.space :=
    zV (D.complex.a04
      (Finset.singleton_subset_iff.mpr (hvs j)))
  have dhb (j : Bool) : center j ∈ J j :=
    (D.complex.m6 (s j)).vertices_subset_space
      (D.complex.blJ (D.aKw (hs j)))
  have mUF (j : Bool) : center j ∈ D.axis.space := by
    let : Fintype D.axis.faces := (D.aJU.subset D.aKw).fintype
    have hm := (D.axis.m6 (s j)).vertices_subset_space
      (D.axis.blJ (hs j))
    exact D.axis.azA.aaN.subset
      (zV (D.axis.bbp (s j)) hm)
  have mUG (j : Bool) : center j ∈ Z ∩ (V.link v).space :=
    ⟨⟨hJV j (dhb j), mUF j⟩,
      D.f9o (s j) (hs j) (hcard j) v (hvs j) (dhb j)⟩
  have hne : center false ≠ center true := by
    intro he
    exact alO (congrArg Subtype.val (D.complex.aGt
      (a₁ := ⟨s false, D.aKw (hs false)⟩) (a₂ := ⟨s true, D.aKw (hs true)⟩) he))
  have fq : Z ∩ (V.link v).space = {center false, center true} := by
    obtain ⟨a, b, _, hp⟩ := hZ.brT
    have hm (j : Bool) : center j ∈ ({a, b} : Set (D.sample → ℝ × V3)) :=
      hp.subset (mUG j)
    rw [hp]
    rcases hm false with h₀ | h₀ <;> rcases hm true with h₁ | h₁
    · exact False.elim (hne (h₀.trans h₁.symm))
    · simp only [h₀, show center true = b from h₁]
    · rw [h₀, show center true = a from h₁, pair_comm]
    · exact False.elim (hne (h₀.trans h₁.symm))
  rw [fq] at hZ
  exact ⟨fq, hne, hZ, hZ.aDH hne⟩
open Classical in
theorem anD.mUH
    {X ι : Type*} [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
    {old : anM e f R} {i : old.Index}
    (D : anD old i) [Fintype D.complex.faces]
    (lP : D.core ⊆ interior R)
    (v : D.sample → ℝ × V3) (hv : v ∈ D.axis.vertices)
    (s : Bool → Finset (D.sample → ℝ × V3)) (hs : ∀ j, s j ∈ D.axis.faces)
    (hcard : ∀ j, (s j).card = 2) (hvs : ∀ j, v ∈ s j)
    (hdisj : Disjoint (D.complex.m6 (s false)).space
      (D.complex.m6 (s true)).space) :
    let V := D.complex.m6 {v}
    let Z := V.space ∩ D.axis.space
    Z ∩ (V.link v).space = {(s false).centroid ℝ id, (s true).centroid ℝ id} ∧
      (s false).centroid ℝ id ≠ (s true).centroid ℝ id ∧
      c8 ℝ Z {(s false).centroid ℝ id, (s true).centroid ℝ id} ∧
      ∃ z : Icc (0 : ℝ) 1 ≃ₜ Z, z.f8 ∧
        (z ⟨0, le_rfl, zero_le_one⟩ : D.sample → ℝ × V3) = (s false).centroid ℝ id ∧
        (z ⟨1, zero_le_one, le_rfl⟩ : D.sample → ℝ × V3) = (s true).centroid ℝ id := by
  apply D.mUE lP v hv s hs hcard hvs
  intro he
  have hc := (D.complex.m6 (s false)).vertices_subset_space
    (D.complex.blJ (D.aKw (hs false)))
  exact disjoint_left.mp hdisj hc (he ▸ hc)
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology Geometry.SimplicialComplex
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
open Classical in
set_option maxHeartbeats 800000 in
theorem anD.mUN
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {f : V2 → X} {R : Set X}
    {old : anM e f R} {i : old.Index}
    (D : anD old i) [Fintype D.complex.faces]
    (lP : D.core ⊆ interior R)
    (v : D.sample → ℝ × V3) (hv : v ∈ D.axis.vertices)
    {x y : V2} (C : aU6 e f R x y)
    (hC : MapsTo (fun z ↦ (D.inverse z : X)) (D.complex.jZ v).space C.chart.source)
    (n8 : (D.complex.jZ v).n9 (fun z ↦ C.chart (D.inverse z)))
    (mJ : ∀ z ∈ (D.complex.jZ v).space,
      z ∈ D.axis.space ↔ (D.inverse z : X) ∈ R ∧
        C.chart (D.inverse z) 0 = 0 ∧ C.chart (D.inverse z) 1 = 0)
    (aer : ∀ j : Fin 2,
      ((D.complex.jZ v).ayT
        {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0}).space =
      (D.complex.jZ v).space ∩
        {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0})
    (s : Bool → Finset (D.sample → ℝ × V3)) (hs : ∀ j, s j ∈ D.axis.faces)
    (hcard : ∀ j, (s j).card = 2) (hvs : ∀ j, v ∈ s j)
    (hdisj : Disjoint (D.complex.m6 (s false)).space
      (D.complex.m6 (s true)).space) (signs : Fin 2 → Bool) :
    ∃ z ∈ (D.complex.m6 {v}).space,
      z ∈ ((D.complex.m6 {v}).link v).space ∧
      (∀ j, z ∉ (D.complex.m6 (s j)).space) ∧
      ∀ j : Fin 2, if signs j then 0 < C.chart (D.inverse z) j.castSucc
        else C.chart (D.inverse z) j.castSucc < 0 := by
  classical
  let V := D.complex.m6 {v}
  let J := fun j => (D.complex.m6 (s j)).space
  have oq := mUO D.complex D.homeomorph D.inverse
    D.aU4 v (D.aKw hv) (D.f9r v hv) C.chart
    (by convert hC using 1; congr 3; exact Subsingleton.elim _ _)
    (by convert n8 using 1; congr 2; exact Subsingleton.elim _ _)
  obtain ⟨C0, L, theta, hcompact, hconvex, hzero, _, _, _, _, ace, hmarks⟩ := oq
  have e22 (z : V.space) : (z : D.sample → ℝ × V3) ∈ (V.link v).space ↔
      (theta z : V3) ∈ frontier C0 := by
    convert ace z using 1
    apply Iff.of_eq
    congr 4
    exact Subsingleton.elim _ _
  have c5v : v ∈ (D.complex.jZ v).space := by
    apply (D.complex.jZ v).vertices_subset_space
    exact ⟨D.aKw hv, by simpa using (show {v} ∈ D.complex.faces from D.aKw hv)⟩
  have aom := (mJ v c5v).mp (D.axis.vertices_subset_space hv)
  have cEO (j : Fin 2) (z : V.space) :
      ((theta z : V3) j.castSucc = 0 ↔ C.chart (D.inverse z) j.castSucc = 0) ∧
      (0 ≤ (theta z : V3) j.castSucc ↔ 0 ≤ C.chart (D.inverse z) j.castSucc) := by
    have hj : C.chart (D.inverse v) j.castSucc = 0 := by
      fin_cases j
      · exact aom.2.1
      · exact aom.2.2
    simpa only [Pi.sub_apply, hj, sub_zero] using hmarks j.castSucc z
  have hJV (j : Bool) : J j ⊆ V.space :=
    zV (D.complex.a04
      (Finset.singleton_subset_iff.mpr (hvs j)))
  have hJ (j : Bool) : Qc (J j) :=
    (D.complex.m6 (s j)).adC
      (D.complex.cwl (s j))
  have nZ (b : Bool) : ∃ z : V.space, (z : D.sample → ℝ × V3) ∈ J b ∧
      (theta z : V3) ∈ frontier C0 ∧ (theta z : V3) ∈ cpI signs := by
    obtain ⟨a, b', hab, hQ, _, _, _, _, cw4⟩ := D.iTi lP (s b)
      (hs b) (hcard b) v (hvs b) C hC n8 mJ aer signs
    obtain ⟨z, hzQ, d8F⟩ := hQ.sdiff_nonempty
    have hstrict (j : Fin 2) : if signs j then 0 < C.chart (D.inverse z) j.castSucc
        else C.chart (D.inverse z) j.castSucc < 0 := by
      have hne : C.chart (D.inverse z) j.castSucc ≠ 0 := by
        intro he
        apply d8F
        right
        fin_cases j
        · exact Or.inl ⟨hzQ, he⟩
        · exact Or.inr ⟨hzQ, he⟩
      have hw := hzQ.2 j
      cases hj : signs j <;> simp only [ax3.side, hj, Bool.false_eq_true,
        if_false, if_true] at hw ⊢
      · exact lt_of_le_of_ne hw hne
      · exact lt_of_le_of_ne hw (Ne.symm hne)
    let zv : V.space := ⟨z, hJV b hzQ.1⟩
    refine ⟨zv, hzQ.1, (e22 zv).mp (cw4 hzQ), ?_⟩
    intro j
    have hj := hstrict j
    cases he : signs j <;> simp only [he, Bool.false_eq_true, if_false, if_true] at hj ⊢
    · exact lt_of_not_ge (fun h => not_le_of_gt hj ((cEO j zv).2.mp h))
    · refine lt_of_le_of_ne ((cEO j zv).2.mpr hj.le) ?_
      intro heq
      exact hj.ne' ((cEO j zv).1.mp heq.symm)
  obtain ⟨z, avH, cV9, hzJ⟩ :=
    mUP theta hcompact hconvex hzero
      J hJ hJV hdisj signs nZ
  refine ⟨z, z.property, (e22 z).mpr avH, hzJ, ?_⟩
  intro j
  have hj := cV9 j
  cases he : signs j <;> simp only [he, Bool.false_eq_true, if_false, if_true] at hj ⊢
  · exact lt_of_not_ge (fun h => not_le_of_gt hj ((cEO j z).2.mpr h))
  · refine lt_of_le_of_ne ((cEO j z).2.mp hj.le) ?_
    intro heq
    exact hj.ne' ((cEO j z).1.mpr heq.symm)
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "Sphere" => sphere (0 : V3) 1
local notation "I" => Icc (0 : ℝ) 1
theorem oG.aaX7
    {E X ι : Type*} [Qd E] [Qg ℝ E] [FiniteDimensional ℝ E]
    [Qb X] [T2Space X]
    {e : ι → Qa X V3} {B : Set X}
    (s : oG e B)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (N : SimplicialComplex ℝ E) (hN : N.faces.Finite) (c : E × ℝ → X)
    (hc : e5 e c (N.space ×ˢ Icc (-1 : ℝ) 1))
    (hci : InjOn c (N.space ×ˢ Icc (-1 : ℝ) 1))
    {ε : ℝ} (hε : 0 < ε) (hεle : ε ≤ 1) (side : Bool)
    (hB : B = c '' (N.space ×ˢ {if side then ε else -ε})) :
    ∃ F : V3 × ℝ → X, e5 e F (Sphere ×ˢ I) ∧
      InjOn F (Sphere ×ˢ I) ∧
      F '' (Sphere ×ˢ I) = c '' (N.space ×ˢ Icc (-ε) ε) ∧
      (∀ x ∈ Sphere, F (x,1) = s.map x) ∧
      (∀ x ∈ Sphere, F (x,0) ∈ c '' (N.space ×ˢ {if side then -ε else ε})) ∧
      F '' (Sphere ×ˢ {(0 : ℝ)}) = c '' (N.space ×ˢ {if side then -ε else ε}) := by
  classical
  let δ := if side then ε else -ε
  have hδ : δ ∈ Icc (-1 : ℝ) 1 := by cases side <;> dsimp [δ] <;> constructor <;> linarith
  let A : E →ᴬ[ℝ] E × ℝ :=
    (ContinuousAffineMap.id ℝ E).prod (ContinuousAffineMap.const ℝ E δ)
  have hA : fF A N.space :=
    ⟨N,hN,rfl,N.wY A⟩
  have sO : e5 e (fun x => c (x,δ)) N.space :=
    hc.afH N hN hA (fun x hx => ⟨hx,hδ⟩)
  have kf9 : InjOn (fun x => c (x,δ)) N.space := by
    intro x hx y hy hxy
    exact congrArg Prod.fst (hci ⟨hx,hδ⟩ ⟨hy,hδ⟩ hxy)
  have bSy : (fun x => c (x,δ)) '' N.space = B := by
    rw [hB]
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨(y,δ),⟨hy,rfl⟩,rfl⟩
    · rintro ⟨⟨y,t⟩,⟨hy,ht⟩,hval⟩
      have ht' : t = δ := ht
      exact ⟨y,hy,by simpa only [ht'] using hval⟩
  let : CompactSpace N.space := isCompact_iff_compactSpace.mp (N.adC hN)
  let H0 : N.space ≃ₜ ((fun x => c (x,δ)) '' N.space) :=
    Continuous.homeoOfEquivCompactToT2
      (f := Equiv.Set.imageOfInjOn (fun x => c (x,δ)) N.space kf9)
      (sO.continuousOn.domRestrict.subtype_mk _)
  let H := H0.trans (Homeomorph.setCongr bSy)
  have anh (x : N.space) : (H x : X) = c ((x : E),δ) := rfl
  let q : V3 → E := fun x =>
    if hx : x ∈ Sphere then H.symm (s.parametrization ⟨x,hx⟩) else 0
  have abR (x : Sphere) : q x = (H.symm (s.parametrization x) : E) := by
    simp only [q,dif_pos x.property]
  have hqN : MapsTo q Sphere N.space := by
    intro x hx
    rw [abR ⟨x,hx⟩]
    exact (H.symm (s.parametrization ⟨x,hx⟩)).property
  have aVd : ContinuousOn q Sphere := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have h := continuous_subtype_val.comp (H.symm.continuous.comp s.parametrization.continuous)
    convert h using 1
    funext x
    exact abR x
  have e14 (x : V3) (hx : x ∈ Sphere) : c (q x,δ) = s.map x := by
    rw [abR ⟨x,hx⟩,← anh,H.apply_symm_apply,s.map_eq ⟨x,hx⟩]
  obtain ⟨L,hL,hLS⟩ := a2d (ι := Fin 3)
  have hq : fF q Sphere := by
    have hcomp : e5 e ((fun x => c (x,δ)) ∘ q) Sphere :=
      s.afd.congr (fun x hx => (e14 x hx).symm)
    have h := sO.a4T lV kf9 L hL
      (aVd.mono hLS.subset) (fun x hx => hqN (hLS.subset hx)) (hLS.symm ▸ hcomp)
    exact hLS ▸ h
  have hqi : InjOn q Sphere := by
    intro x hx y hy heq
    rw [abR ⟨x,hx⟩,abR ⟨y,hy⟩] at heq
    exact congrArg Subtype.val (s.parametrization.injective (H.symm.injective (Subtype.ext heq)))
  have kdo : q '' Sphere = N.space := by
    apply Subset.antisymm (by rintro _ ⟨x,hx,rfl⟩; exact hqN hx)
    intro y hy
    let x := s.parametrization.symm (H ⟨y,hy⟩)
    refine ⟨x,x.property,?_⟩
    rw [abR x,s.parametrization.apply_symm_apply,H.symm_apply_apply]
  let T : ℝ →ᴬ[ℝ] ℝ :=
    δ • (2 • ContinuousAffineMap.id ℝ ℝ - ContinuousAffineMap.const ℝ ℝ 1)
  have bmv (t : ℝ) : T t = (2*t-1)*δ := by simp [T,mul_comm]
  obtain ⟨_,_,_,_,_,_,⟨_,⟨J,hJ,hJI,_⟩,_⟩,_⟩ := aa2 zero_lt_one
  have hT : fF T I := ⟨J,hJ,hJI,J.wY T⟩
  let G := Prod.map q T
  have hG : fF G (Sphere ×ˢ I) := hq.prodMap hT
  have bt2 (t : ℝ) (ht : t ∈ I) : T t ∈ Icc (-ε) ε := by
    rw [bmv]
    cases side <;> dsimp [δ] <;> constructor <;> nlinarith [ht.1,ht.2]
  have fuh (z : V3 × ℝ) (hz : z ∈ Sphere ×ˢ I) : G z ∈ N.space ×ˢ Icc (-1 : ℝ) 1 :=
    ⟨hqN hz.1,by change -1 ≤ T z.2; linarith [(bt2 z.2 hz.2).1],
      by change T z.2 ≤ 1; linarith [(bt2 z.2 hz.2).2]⟩
  let F := c ∘ G
  have hF : e5 e F (Sphere ×ˢ I) := by
    obtain ⟨M,hM,hMS,q7⟩ := hG
    rw [← hMS]
    exact hc.afH M hM ⟨M,hM,rfl,q7⟩
      (fun z hz => fuh z (hMS.subset hz))
  have hδne : δ ≠ 0 := by cases side <;> dsimp [δ] <;> linarith
  have hFi : InjOn F (Sphere ×ˢ I) := by
    intro x hx y hy hxy
    have heq := hci (fuh x hx) (fuh y hy) hxy
    apply Prod.ext
    · exact hqi hx.1 hy.1 (congrArg Prod.fst heq)
    · have ht := congrArg Prod.snd heq
      change T x.2 = T y.2 at ht
      rw [bmv,bmv] at ht
      have ht' := mul_right_cancel₀ hδne ht
      linarith
  have a15 : G '' (Sphere ×ˢ I) = N.space ×ˢ Icc (-ε) ε := by
    apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      exact ⟨hqN hz.1,bt2 z.2 hz.2⟩
    · rintro ⟨y,t⟩ ⟨hy,ht⟩
      obtain ⟨x,hx,hqx⟩ := kdo.symm.subset hy
      have hpos : 0 < 2*ε := by positivity
      have hcase (u : ℝ) (hu : u ∈ I) (hTu : T u = t) : (y,t) ∈ G '' (Sphere ×ˢ I) :=
        ⟨(x,u),⟨hx,hu⟩,Prod.ext hqx hTu⟩
      cases side
      · apply hcase ((ε-t)/(2*ε))
        · exact ⟨div_nonneg (by linarith [ht.2]) hpos.le,
            (div_le_iff₀ hpos).mpr (by linarith [ht.1])⟩
        · rw [bmv]
          dsimp [δ]
          field_simp
          ring
      · apply hcase ((t+ε)/(2*ε))
        · exact ⟨div_nonneg (by linarith [ht.1]) hpos.le,
            (div_le_iff₀ hpos).mpr (by linarith [ht.2])⟩
        · rw [bmv]
          dsimp [δ]
          field_simp
          ring
  refine ⟨F,hF,hFi,(image_image c G (Sphere ×ˢ I)).symm.trans
    (congrArg (image c) a15),?_,?_,?_⟩
  · intro x hx
    change c (q x,T 1) = s.map x
    simpa only [bmv,mul_one,sub_self,one_mul,show (2 : ℝ)-1=1 by norm_num] using e14 x hx
  · intro x hx
    refine ⟨(q x,T 0),⟨hqN hx,?_⟩,rfl⟩
    change T 0 = _
    rw [bmv]
    cases side <;> simp [δ]
  · have aGz : T 0 = if side then -ε else ε := by
      rw [bmv]
      cases side <;> simp [δ]
    ext x
    constructor
    · rintro ⟨⟨z,t⟩,⟨hz,ht⟩,rfl⟩
      have ht0 : t = 0 := ht
      subst t
      exact ⟨(q z,T 0),⟨hqN hz,aGz⟩,rfl⟩
    · rintro ⟨⟨y,t⟩,⟨hy,ht⟩,rfl⟩
      obtain ⟨z,hz,hqz⟩ := kdo.symm.subset hy
      refine ⟨(z,0),⟨hz,rfl⟩,?_⟩
      change c (q z,T 0) = c (y,t)
      rw [hqz,aGz,show t = (if side then -ε else ε) from ht]
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "Annulus" => m9 8 1
local notation "J" => Icc (-(1 / 2 : ℝ)) (1 / 2)
theorem qXl
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
    (P : uY e R j) :
    ∃ f : P2 → X, e5 e f Annulus ∧ InjOn f Annulus ∧
      f '' Annulus = P.map '' (Q ×ˢ J) ∧
      ∀ b : Bool, (fun z : Annulus => f z) '' {z | depth 8 z = if b then 1 else -1} =
        P.map '' (Q ×ˢ {if b then (1 / 2 : ℝ) else -(1 / 2)}) := by
  obtain ⟨a,ha,hai,aM5,kgZ⟩ := qVG
  have kL : Q ×ˢ J ⊆ D ×ˢ Icc (-1 : ℝ) 1 := by
    rintro z ⟨hzQ,hzt⟩
    exact ⟨sphere_subset_closedBall hzQ,by linarith [hzt.1],by linarith [hzt.2]⟩
  have kg0 : MapsTo a Annulus (Q ×ˢ J) := fun x hx =>
    aM5.subset (mem_image_of_mem a hx)
  have hf : e5 e (P.map ∘ a) Annulus := by
    obtain ⟨K,hK,hKs,q7⟩ := ha
    rw [← hKs]
    exact P.polyhedral.afH K hK ⟨K,hK,rfl,q7⟩
      (fun x hx => kL (kg0 (hKs.subset hx)))
  have hfi : InjOn (P.map ∘ a) Annulus := by
    intro x hx y hy hxy
    exact hai hx hy (P.injective (kL (kg0 hx)) (kL (kg0 hy)) hxy)
  refine ⟨P.map ∘ a,hf,hfi,
    (image_image P.map a Annulus).symm.trans (congrArg (image P.map) aM5),?_⟩
  intro b
  apply Subset.antisymm
  · rintro _ ⟨z,hz,rfl⟩
    refine ⟨a z,⟨(kg0 z.property).1,?_⟩,rfl⟩
    change (a z).2 = _
    rw [kgZ z z.property,hz]
    cases b <;> norm_num
  · rintro _ ⟨z,hz,rfl⟩
    have hzJ : z ∈ Q ×ˢ J := by
      refine ⟨hz.1,?_⟩
      rw [show z.2 = if b then (1 / 2 : ℝ) else -(1 / 2) from hz.2]
      cases b <;> norm_num
    obtain ⟨x,hx,hax⟩ := aM5.symm.subset hzJ
    refine ⟨⟨x,hx⟩,?_,congrArg P.map hax⟩
    change depth 8 x = _
    have hh := kgZ x hx
    rw [hax] at hh
    have ht : z.2 = if b then (1 / 2 : ℝ) else -(1 / 2) := hz.2
    cases b <;> simp only [Bool.false_eq_true,if_false,if_true] at ht ⊢ <;> linarith
end PoincareMT.aY.uY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "P3" => ((ℝ × ℝ) × ℝ)
local notation "Sphere" => sphere (0 : V3) 1
local notation "Annulus" => m9 8 1
local notation "I" => Icc (0 : ℝ) 1
theorem oG.qXm
    {X ι : Type*} [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {S : Set X}
    (s : oG e S)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (f : P2 → X) (hf : e5 e f Annulus)
    (hfi : InjOn f Annulus) (hfS : MapsTo f Annulus S)
    (p : S) (hp : (p : X) ∉ f '' Annulus) :
    ∃ (g : P2 → V3) (k q : Bool → Set V3) (C : Bool → Set (V3 × ℝ)),
      fF g Annulus ∧ MapsTo g Annulus Sphere ∧
      (∀ z ∈ Annulus, s.map (g z) = f z) ∧
      s.map '' (g '' Annulus) = f '' Annulus ∧
      (∀ b, c8 P2 (k b) (q b) ∧ k b ⊆ Sphere ∧
        k b ∩ (g '' Annulus) = q b ∧
        s.map '' q b = (fun z : Annulus => f z) ''
          {z | depth 8 z = if b then 1 else -1} ∧
        (s.map '' k b) ∩ (f '' Annulus) = s.map '' q b) ∧
      Disjoint (s.map '' k true) (s.map '' k false) ∧
      ((s.map '' k true) ∪ (s.map '' k false)) ∪ (f '' Annulus) = S ∧
      ∀ b,
        let A := Sphere \ (k b \ q b)
        c8 P2 A (q b) ∧ k (!b) ∪ (g '' Annulus) = A ∧
        c8 P2 (C b) (q b ×ˢ {(1 : ℝ)}) ∧
        c8 P2 (k (!b) ×ˢ {(1 : ℝ)}) (q (!b) ×ˢ {(1 : ℝ)}) ∧
        c8 P3 (A ×ˢ I)
          (((g '' Annulus) ×ˢ {(1 : ℝ)}) ∪ (C b ∪ (k (!b) ×ˢ {(1 : ℝ)}))) ∧
        C b ∩ ((g '' Annulus) ×ˢ {(1 : ℝ)}) = q b ×ˢ {(1 : ℝ)} ∧
        (k (!b) ×ˢ {(1 : ℝ)}) ∩ ((g '' Annulus) ×ˢ {(1 : ℝ)}) =
          q (!b) ×ˢ {(1 : ℝ)} ∧
        Disjoint (k (!b) ×ˢ {(1 : ℝ)}) (C b) := by
  obtain ⟨g,c,hg,hc,azf,hgS,hvalue,himage⟩ :=
    s.aaYy lV f hf hfi hfS
  let p0 := s.parametrization.symm p
  have hp0 : (p0 : V3) ∉ g '' Annulus := by
    intro h
    have hmem := himage.subset (mem_image_of_mem s.map h)
    rw [s.map_eq p0,s.parametrization.apply_symm_apply] at hmem
    exact hp hmem
  have sW : g '' Annulus ⊆ Sphere := by rintro _ ⟨x,hx,rfl⟩; exact hgS hx
  obtain ⟨k,q,C,hq,hk,hdis,hcover,hprod⟩ :=
    qVW c hc sW p0 hp0
  have hs : InjOn s.map Sphere := by
    intro x hx y hy hxy
    rw [s.map_eq ⟨x,hx⟩,s.map_eq ⟨y,hy⟩] at hxy
    exact congrArg Subtype.val (s.parametrization.injective (Subtype.ext hxy))
  have bSy : s.map '' Sphere = S := by
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      rw [s.map_eq ⟨x,hx⟩]
      exact (s.parametrization ⟨x,hx⟩).property
    · intro x hx
      exact ⟨s.parametrization.symm ⟨x,hx⟩,(s.parametrization.symm ⟨x,hx⟩).property,
        (s.map_eq _).trans (congrArg Subtype.val (s.parametrization.apply_symm_apply _))⟩
  refine ⟨g,k,q,C,hg,hgS,hvalue,himage,?_,?_,?_,?_⟩
  · intro b
    refine ⟨(hk b).1,(hk b).2.1,(hk b).2.2,?_,?_⟩
    · rw [hq b,image_image]
      apply image_congr
      intro z _
      rw [azf z]
      exact hvalue z z.property
    · rw [← himage,← hs.image_inter (hk b).2.1 sW,(hk b).2.2]
  · apply disjoint_left.mpr
    rintro x ⟨a,ha,rfl⟩ ⟨b,hb,hab⟩
    exact disjoint_left.mp hdis ha
      (hs ((hk false).2.1 hb) ((hk true).2.1 ha) hab ▸ hb)
  · rw [← himage,← image_union,← image_union,hcover,bSy]
  · intro b
    obtain ⟨hA,aH8,_,hC,hcap,hball,nZ,kgO,dXN⟩ := hprod b
    exact ⟨hA,aH8,hC,hcap,hball,nZ,kgO,dXN⟩
end PoincareMT.aY
end
section
open Set Geometry aoI
namespace PoincareMT.aY.bc0
theorem aaP8
    {E : Type*} [Qd E] [Qg ℝ E] [FiniteDimensional ℝ E]
    (K : SimplicialComplex ℝ E) {s : Finset E} (hs : s ∈ K.faces) (hs3 : s.card = 3) :
    ∃ (F : (ℝ × ℝ) →ᴬ[ℝ] E) (R : E →ᴬ[ℝ] (ℝ × ℝ)),
      Function.LeftInverse R F ∧
      EqOn (F ∘ R) id (convexHull ℝ (s : Set E)) ∧
      F '' base = convexHull ℝ (s : Set E) ∧
      F '' vertices = (s : Set E) ∧
      F '' frontier base = intrinsicFrontier ℝ (convexHull ℝ (s : Set E)) := by
  classical
  obtain ⟨v0, v1, v2, h01, h02, h12, hv⟩ := Finset.card_eq_three.mp hs3
  obtain ⟨F, R, hRF, hFR, hF0, hF1, hF2, aaP9, _, _, _⟩ :=
    K.gRl h01 h02 h12 (hv ▸ hs)
  have n8 : F '' base = convexHull ℝ (s : Set E) := by
    simpa only [bD3, hv, Finset.coe_insert, Finset.coe_singleton] using aaP9
  have am4 : F '' vertices = (s : Set E) := by
    simp only [vertices, image_insert_eq, image_singleton, hF0, hF1, hF2, hv,
      Finset.coe_insert, Finset.coe_singleton]
  have cW : F '' frontier base = intrinsicFrontier ℝ (convexHull ℝ (s : Set E)) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have bOe := bNf.1 hy
      have hFx := n8.subset (mem_image_of_mem F bOe)
      apply (fsX F R hRF
        (by simpa only [bD3] using n8) hFx).mp
      simpa only [hRF y, ← bD3] using hy
    · intro hx
      have hxT : x ∈ convexHull ℝ (s : Set E) :=
        intrinsicFrontier_subset (s.finite_toSet.isCompact_convexHull ℝ).isClosed hx
      obtain ⟨y, hy, rfl⟩ := n8.symm.subset hxT
      refine ⟨y, ?_, rfl⟩
      have hh := (fsX F R hRF
        (by simpa only [bD3] using n8)
        (n8.subset (mem_image_of_mem F hy))).mpr hx
      simpa only [hRF y, ← bD3] using hh
  refine ⟨F, R, hRF, ?_, n8, am4, cW⟩
  intro x hx
  apply hFR
  apply convexHull_subset_affineSpan
  simpa only [hv, Finset.coe_insert, Finset.coe_singleton] using hx
theorem qWt
    {E : Type*} [Qb E]
    {F : (ℝ × ℝ) → E} {R : E → ℝ × ℝ}
    (hF : Qe F) (hR : Qe R) (hRF : Function.LeftInverse R F)
    {T : Set (ℝ × ℝ)} {x : ℝ × ℝ} (hx : x ∈ T) :
    F '' connectedComponentIn T x = connectedComponentIn (F '' T) (F x) := by
  apply Subset.antisymm (hF.continuousOn.image_connectedComponentIn_subset hx)
  intro y hy
  have hRy := hR.continuousOn.image_connectedComponentIn_subset (mem_image_of_mem F hx)
    (mem_image_of_mem R hy)
  have hRT : R '' (F '' T) = T := by
    rw [image_image]
    exact (image_congr fun z _ => hRF z).trans (image_id T)
  rw [hRT, hRF x] at hRy
  obtain ⟨z, hz, rfl⟩ := connectedComponentIn_subset _ _ hy
  exact ⟨z, hRF z ▸ hRy, rfl⟩
end PoincareMT.aY.bc0
end
section
open Set Geometry aoI
namespace PoincareMT.aY.bc0
theorem aaQk {a b u v : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : ({(0, b), (a, 0)} : Set (ℝ × ℝ)) = {(0, v), (u, 0)}) : a = u ∧ b = v := by
  constructor
  · have hm := h.subset (show (a, (0 : ℝ)) ∈ ({(0, b), (a, 0)} : Set (ℝ × ℝ)) by simp)
    rcases hm with he | he
    · exact False.elim (ha.ne' (congrArg Prod.fst he))
    · exact congrArg Prod.fst (mem_singleton_iff.mp he)
  · have hm := h.subset (show ((0 : ℝ), b) ∈ ({(0, b), (a, 0)} : Set (ℝ × ℝ)) by simp)
    rcases hm with he | he
    · exact congrArg Prod.snd he
    · exact False.elim (hb.ne' (congrArg Prod.snd (mem_singleton_iff.mp he)))
theorem aaQl
    {ι : Type*} [Finite ι] (D : ι → Set (ℝ × ℝ)) (p q : ι → ℝ × ℝ)
    (hD : ∀ k, c8 ℝ (D k) {p k, q k})
    (hsub : ∀ k, D k ⊆ base)
    (lW : ∀ k, ({p k, q k} : Set (ℝ × ℝ)) = D k ∩ frontier base)
    (hdis : Pairwise fun i j => Disjoint (D i) (D j))
    (hpv : ∀ k, p k ∉ vertices) (hqv : ∀ k, q k ∉ vertices)
    (hleft : ∀ k, ¬ ({p k, q k} : Set (ℝ × ℝ)) ⊆ {0} ×ˢ Icc (0 : ℝ) 1)
    (acR : ∀ k, ¬ ({p k, q k} : Set (ℝ × ℝ)) ⊆ Icc (0 : ℝ) 1 ×ˢ {0})
    (hdiagonal : ∀ k, ¬ ({p k, q k} : Set (ℝ × ℝ)) ⊆ {x ∈ base | x.1 + x.2 = 1}) :
    ∃ (c : ι → Fin 3) (a b : ι → ℝ),
      (∀ i, a i ∈ Ioo (0 : ℝ) 1) ∧ (∀ i, b i ∈ Ioo (0 : ℝ) 1) ∧
      (∀ i, asg (c i) '' ({p i, q i} : Set (ℝ × ℝ)) = {(0, b i), (a i, 0)}) ∧
      Nat.card {i : ι // ∃ j, c j = c i ∧ a i < a j} + Nat.card (range c) = Nat.card ι ∧
      Nat.card (range c) ≤ 3 ∧
      ∃ (n : {i : ι // ∃ j, c j = c i ∧ a i < a j} → ι)
        (M : {i : ι // ∃ j, c j = c i ∧ a i < a j} → Set (ℝ × ℝ)),
        Function.Injective M ∧
        ∀ i, c (n i) = c i ∧ a i < a (n i) ∧
          c8 (ℝ × ℝ) (M i)
            (D i ∪ (D (n i) ∪ asg (c i) '' bKf (a i) (b i) (a (n i)) (b (n i)))) ∧
          M i ∩ frontier base = asg (c i) '' bKf (a i) (b i) (a (n i)) (b (n i)) ∧
          (∀ k : ι, k ≠ (i : ι) → k ≠ n i → Disjoint (D k) (M i)) ∧
          (∀ x ∈ M i \ (D i ∪ D (n i)),
            connectedComponentIn (base \ ⋃ k, D k) x = M i \ (D i ∪ D (n i)) ∧
            closure (connectedComponentIn (base \ ⋃ k, D k) x) = M i) ∧
          ∃ G : (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 : Set (ℝ × ℝ)) ≃ₜ M i,
            G.f8 ∧
            (∀ x, (G x : ℝ × ℝ) ∈ D i ↔ (x : ℝ × ℝ).2 = 0) ∧
            (∀ x, (G x : ℝ × ℝ) ∈ D (n i) ↔ (x : ℝ × ℝ).2 = 1) ∧
            (∀ x, (G x : ℝ × ℝ) ∈ asg (c i) '' ({0} ×ˢ Icc (b i) (b (n i))) ↔
              (x : ℝ × ℝ).1 = 0) ∧
            (∀ x, (G x : ℝ × ℝ) ∈ asg (c i) '' (Icc (a i) (a (n i)) ×ˢ {0}) ↔
              (x : ℝ × ℝ).1 = 1) := by
  classical
  obtain ⟨c, a, b, ha, hb, htype, _, hcard, hbound⟩ :=
    aaQm D p q hD lW hdis hpv hqv hleft acR hdiagonal
  let Good := {i : ι // ∃ j, c j = c i ∧ a i < a j}
  have hex (i : Good) := aaP5 D p q hD hsub lW hdis
    hleft acR hdiagonal (c i) i (ha i) (hb i) (htype i) (by
      obtain ⟨j, hjc, hij⟩ := i.property
      exact ⟨j, a j, ha j, b j, hb j, hjc ▸ htype j, hij⟩)
  choose n u hu v hv hne hn hlt M hM hMB abZ xO G hG hGW hGZ hGL hGR using hex
  have hnc (i : Good) : c (n i) = c i :=
    qWs (ha (n i)) (hb (n i)) (htype (n i)) (hn i)
  have azl (i : Good) : a (n i) = u i ∧ b (n i) = v i := by
    have he := htype (n i)
    rw [hnc i] at he
    exact aaQk (ha (n i)).1 (hb (n i)).1 (he.symm.trans (hn i))
  have clG (i : Good) : a i < a (n i) := (azl i).1.symm ▸ hlt i
  have an4 (i : Good) : D i ⊆ M i := fun x hx => (hM i).1 (Or.inl hx)
  have hMi : Function.Injective M := by
    intro i j he
    apply Subtype.ext
    by_contra qWv
    have hi : (i : ι) = n j := by
      by_contra iPD
      obtain ⟨x, hx⟩ := (hD i).isConnected.nonempty
      exact disjoint_left.mp (abZ j i qWv iPD) hx (he ▸ an4 i hx)
    have hj : (j : ι) = n i := by
      by_contra hnji
      obtain ⟨x, hx⟩ := (hD j).isConnected.nonempty
      exact disjoint_left.mp (abZ i j (fun he => qWv he.symm) hnji) hx (he.symm ▸ an4 j hx)
    have hij := clG i
    have hji := clG j
    rw [← hj] at hij
    rw [← hi] at hji
    exact lt_asymm hij hji
  refine ⟨c, a, b, ha, hb, htype, hcard, hbound, n, M, hMi, ?_⟩
  intro i
  refine ⟨hnc i, clG i, ?_, ?_, abZ i, xO i, G i, hG i, hGW i, hGZ i, ?_, ?_⟩
  · simpa only [(azl i).1, (azl i).2] using hM i
  · simpa only [(azl i).1, (azl i).2] using hMB i
  · simpa only [(azl i).2] using hGL i
  · simpa only [(azl i).1] using hGR i
end PoincareMT.aY.bc0
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Ann" => m9 8 1
theorem aaO4
    {E X α : Type*} [Qd E] [Qg ℝ E] [FiniteDimensional ℝ E]
    [Qb X] [T2Space X]
    {e : α → Qa X V3} {R D S : Set X}
    (F : X → E) (hFi : InjOn F R)
    (K : SimplicialComplex ℝ E) (hKs : K.space = F '' R)
    (H : R ≃ₜ K.space) (hH : ∀ x : R, (H x : E) = F x)
    (g : E → R) (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (abw : e5 e (fun z => (g z : X)) K.space)
    (bhB : frontier D ⊆ D) (hDR : D ⊆ R) (hSR : S ⊆ R)
    {J B : Set E} (hJ : J = F '' (D ∩ frontier R))
    (ann : Ann ≃ₜ (F '' frontier D \ (J \ B) : Set E)) (aT9 : ann.f8)
    (egV : ∀ z : Ann, (ann z : E) ∈ J ↔
      depth 8 (z : P2) = -1 ∨ depth 8 (z : P2) = 1)
    {C : Set P2} (hC : C ⊆ {z | -1 < depth 8 z ∧ depth 8 z < 1})
    (aaPo : asa C)
    (aar : Subtype.val '' (ann '' (Subtype.val ⁻¹' C : Set Ann)) = F '' S) :
    ∃ (p : P2 → X) (m : ℕ) (n : Fin m → ℕ) (P : ∀ i, Polygon P2 (n i + 3)),
      e5 e p Ann ∧ InjOn p Ann ∧ p '' C = S ∧
      (∀ i, Function.Injective (P i) ∧ (P i).vH) ∧
      C = ⋃ i, (P i).boundary ℝ ∧
      Pairwise (fun i j => Disjoint ((P i).boundary ℝ) ((P j).boundary ℝ)) ∧
      (∀ i x, x ∈ (P i).boundary ℝ → -1 < depth 8 x ∧ depth 8 x < 1) ∧
      p '' Ann ⊆ frontier D ∧
      frontier D ∩ interior R ⊆ p '' Ann ∧
      p '' {z | -1 < depth 8 z ∧ depth 8 z < 1} ⊆ interior R ∧
      (∀ z : Ann, p z ∈ frontier R ↔
        depth 8 (z : P2) = -1 ∨ depth 8 (z : P2) = 1) ∧
      (∀ z : Ann, F (p z) = (ann z : E)) ∧
      ((∃ i, c8 P2 (closure (P i).inside) ((P i).boundary ℝ) ∧
          e5 e p (closure (P i).inside) ∧
          InjOn p (closure (P i).inside) ∧
          p '' closure (P i).inside ⊆ frontier D ∩ interior R ∧
          p '' closure (P i).inside ∩ S = p '' (P i).boundary ℝ ∧
          Qc (S \ p '' (P i).boundary ℝ) ∧
          ∃ pole, pole ∈ frontier D ∩ frontier R ∧ pole ∉ p '' closure (P i).inside) ∨
        ((∀ i, dO.aeD (8 : ℝ) 1 ⊆ (P i).inside) ∧
          ∀ i j, i ≠ j → closure (P i).inside ⊆ (P j).inside ∨
            closure (P j).inside ⊆ (P i).inside)) := by
  have kfI : C ⊆ Ann := fun z hz => arO.mpr
    ⟨(hC hz).1.le,(hC hz).2.le⟩
  obtain ⟨p,bG1,hpi,ah0,aMk,hpC,hpF⟩ := qVa
    F hFi K hKs H hH g hg abw (bhB.trans hDR) bhB hSR hJ ann aT9
      egV kfI aar
  obtain ⟨m,n,P,hP,hcover,hdis⟩ := aaPo
  have mLG (i : Fin m) : (P i).boundary ℝ ⊆ C :=
    (subset_iUnion (fun j => (P j).boundary ℝ) i).trans hcover.symm.subset
  have ahb (i : Fin m) (x : P2) (hx : x ∈ (P i).boundary ℝ) := hC (mLG i hx)
  have cQU (z : Ann) : p z ∈ frontier R ↔
      depth 8 (z : P2) = -1 ∨ depth 8 (z : P2) = 1 := by
    rw [←egV z,←hpF z,hJ]
    have hpD := bhB (ah0 (mem_image_of_mem p z.property))
    constructor
    · intro hz
      exact ⟨p z,⟨hpD,hz⟩,rfl⟩
    · rintro ⟨x,hx,hxp⟩
      exact hFi (hDR hx.1) (hDR hpD) hxp ▸ hx.2
  have eAJ : frontier D ∩ interior R ⊆ p '' Ann := by
    intro x hx
    have hxA : F x ∈ F '' frontier D \ (J \ B) := by
      refine ⟨mem_image_of_mem F hx.1,?_⟩
      rintro ⟨hxJ,_⟩
      obtain ⟨y,hy,hyx⟩ := hJ.subset hxJ
      exact hy.2.2 ((hFi (hDR hy.1) (interior_subset hx.2) hyx).symm ▸ hx.2)
    let z : Ann := ann.symm ⟨F x,hxA⟩
    refine ⟨z,z.property,hFi (hDR (bhB (ah0 (mem_image_of_mem p z.property))))
      (interior_subset hx.2) ?_⟩
    exact (hpF z).trans (congrArg Subtype.val (ann.apply_symm_apply ⟨F x,hxA⟩))
  refine ⟨p,m,n,P,bG1,hpi,hpC,hP,hcover,hdis,ahb,ah0,eAJ,aMk,cQU,hpF,?_⟩
  rcases aaMW n P (fun i => (hP i).2)
    (fun i => (hP i).1) hdis (by norm_num : 2*(1:ℝ)<8) ahb with aag | aze
  · obtain ⟨i,hd,c0t,aaPp,_,_⟩ := aag
    have kfJ : closure (P i).inside ⊆ Ann := fun z hz =>
      arO.mpr ⟨(c0t hz).1.le,(c0t hz).2.le⟩
    have kS : p '' closure (P i).inside ∩ S = p '' (P i).boundary ℝ := by
      rw [←hpC,←hpi.image_inter kfJ kfI,←hcover] at *
      exact congrArg (fun U => p '' U) aaPp
    have hbody : p '' closure (P i).inside ⊆ frontier D ∩ interior R :=
      subset_inter ((image_mono kfJ).trans ah0) ((image_mono c0t).trans aMk)
    have aaPq : e5 e p (closure (P i).inside) := by
      obtain ⟨_,_,_,_,_,_,⟨_,⟨T,hT,hTs,_⟩,_⟩,_⟩ := hd
      rw [←hTs]
      exact bG1.restrict_finite T hT (hTs.subset.trans kfJ)
    have awd : C \ (P i).boundary ℝ = ⋃ j : {j : Fin m // j ≠ i}, (P j).boundary ℝ := by
      ext z
      constructor
      · rintro ⟨hz,hzi⟩
        obtain ⟨j,hzj⟩ := mem_iUnion.mp (hcover.subset hz)
        exact mem_iUnion.mpr ⟨⟨j,fun heq => hzi (heq ▸ hzj)⟩,hzj⟩
      · intro hz
        obtain ⟨j,hzj⟩ := mem_iUnion.mp hz
        exact ⟨mLG j hzj,fun hzi => disjoint_left.mp (hdis j.property) hzj hzi⟩
    have hcompact : Qc (C \ (P i).boundary ℝ) := by
      rw [awd]
      exact isCompact_iUnion (fun j : {j : Fin m // j ≠ i} => (P j).bJ6)
    have aaPr : p '' (C \ (P i).boundary ℝ) = S \ p '' (P i).boundary ℝ := by
      rw [(hpi.mono kfI).image_sdiff_subset (mLG i),hpC]
    have aaPs : Qc (S \ p '' (P i).boundary ℝ) := aaPr ▸
      hcompact.image_of_continuousOn (bG1.continuousOn.mono (sdiff_subset.trans kfI))
    obtain ⟨pole,bdt,mJ3⟩ := aaNp F hFi
      (bhB.trans hDR) hDR (hbody.trans inter_subset_right) hJ ann egV
    exact Or.inl ⟨i,hd,aaPq,hpi.mono kfJ,hbody,kS,aaPs,pole,bdt,mJ3⟩
  · exact Or.inr aze
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Q" => sphere (0 : V2) 1
local notation "Ann" => m9 8 1
local notation "I" => Icc (0 : ℝ) 1
theorem aaOn :
    ∃ T : Ann ≃ₜ (Q ×ˢ I : Set (V2 × ℝ)), T.f8 ∧
      ∀ z : Ann, (T z : V2 × ℝ).2 = (depth 8 z + 1) / 2 := by
  obtain ⟨a,ha,hai,aM5,hat⟩ := qVG
  let shift : (V2 × ℝ) →ᴬ[ℝ] (V2 × ℝ) :=
    (ContinuousLinearMap.fst ℝ V2 ℝ).toContinuousAffineMap.prod
      ((ContinuousLinearMap.snd ℝ V2 ℝ).toContinuousAffineMap +
        ContinuousAffineMap.const ℝ (V2 × ℝ) (1/2))
  have hs (z : V2 × ℝ) : shift z = (z.1,z.2+1/2) := rfl
  have hsi : Function.Injective shift := by
    intro x y h
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    exact Prod.ext hx (by simpa only [hs,add_left_inj] using hy)
  have himage : (shift ∘ a) '' Ann = Q ×ˢ I := by
    rw [image_comp,aM5]
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      rw [hs]
      exact ⟨hw.1,by linarith [hw.2.1],by linarith [hw.2.2]⟩
    · intro hz
      refine ⟨(z.1,z.2-1/2),⟨hz.1,by linarith [hz.2.1],by linarith [hz.2.2]⟩,?_⟩
      rw [hs]
      simp
  obtain ⟨T,hT,bmv⟩ := (ha.postcomp shift).akI (hsi.injOn.comp hai (mapsTo_univ _ _))
  refine ⟨T.trans (Homeomorph.setCongr himage),hT.setCongr rfl himage,?_⟩
  intro z
  change (T z : V2 × ℝ).2 = _
  rw [bmv]
  change (shift (a z)).2 = _
  rw [hs,hat z z.property]
  ring
theorem qVF
    {E : Type*} [Qd E] [Qg ℝ E] [FiniteDimensional ℝ E]
    {A : Set E} (H : Ann ≃ₜ A) (hH : H.f8)
    (r : Bool → Set E)
    (hr : ∀ i, r i = (fun z : Ann => (H z : E)) ''
      {z | depth 8 z = if i then 1 else -1}) :
    ∃ e : A ≃ₜ (r false ×ˢ I : Set (E × ℝ)), e.f8 ∧
      (∀ i (x : A), (x : E) ∈ r i ↔
        (e x : E × ℝ) ∈ r false ×ˢ {if i then (1 : ℝ) else 0}) ∧
      ∀ x : A, (e x : E × ℝ).2 = (depth 8 (H.symm x : P2) + 1) / 2 := by
  classical
  obtain ⟨T,hT,ju⟩ := aaOn
  let C := T.symm.trans H
  have hC : C.f8 := hT.symm.trans hH
  have hmark (i : Bool) (x : Q ×ˢ I) :
      (C x : E) ∈ r i ↔ x.val.2 = if i then (1 : ℝ) else 0 := by
    rw [hr i]
    have hmem : (C x : E) ∈ (fun z : Ann => (H z : E)) ''
        {z | depth 8 z = if i then 1 else -1} ↔
        depth 8 (T.symm x) = if i then 1 else -1 := by
      constructor
      · rintro ⟨z,hz,hzx⟩
        have hz' : z = T.symm x := H.injective (Subtype.ext hzx)
        simpa only [hz',mem_ofPred_eq] using hz
      · intro hx
        exact ⟨T.symm x,hx,rfl⟩
    rw [hmem]
    have hh := ju (T.symm x)
    rw [T.apply_symm_apply] at hh
    cases i <;> simp only [Bool.false_eq_true,if_false,if_true] <;>
      constructor <;> intro h <;> linarith
  let f : Q → r false := fun x =>
    ⟨(C ⟨(x,0),x.property,by norm_num⟩ : E),(hmark false _).mpr rfl⟩
  have hf : Continuous f := by fun_prop
  have hfi : Function.Injective f := by
    intro x y h
    have hh := C.injective (Subtype.ext (congrArg (fun z : r false => (z : E)) h))
    exact Subtype.ext (congrArg (fun z : Q ×ˢ I => z.val.1) hh)
  have hfs : Function.Surjective f := by
    intro y
    have hyA : (y : E) ∈ A := by
      obtain ⟨z,_,hz⟩ := (hr false).subset y.property
      exact hz ▸ (H z).property
    let z := C.symm ⟨y,hyA⟩
    have hz : z.val.2 = 0 := (hmark false z).mp (by
      change (C (C.symm ⟨y,hyA⟩) : E) ∈ r false
      simpa only [C.apply_symm_apply] using y.property)
    refine ⟨⟨z.val.1,z.property.1⟩,Subtype.ext ?_⟩
    change (C ⟨(z.val.1,0),_⟩ : E) = y
    have heq : (⟨(z.val.1,0),by exact ⟨z.property.1,by norm_num⟩⟩ : Q ×ˢ I) = z :=
      Subtype.ext                                       (Prod.ext rfl hz.symm)
    rw [heq]
    exact congrArg Subtype.val (C.apply_symm_apply _)
  let b := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hfi,hfs⟩) hf
  obtain ⟨K,hK,hKQ⟩ := a2d (ι := Fin 2)
  obtain ⟨D,hD,_,bvi,_⟩ := hC.qNp K hK hKQ b (fun _ => rfl)
  have aae (x : A) : (T (H.symm x) : V2 × ℝ).2 = (D.symm x : E × ℝ).2 := by
    let z := D.symm x
    let q : Q := b.symm ⟨z.val.1,z.property.1⟩
    have hb : (b q : E) = z.val.1 := congrArg Subtype.val (b.apply_symm_apply _)
    have hv := bvi q ⟨z.val.2,z.property.2⟩
    have hz' : (⟨((b q : E),z.val.2),⟨(b q).property,z.property.2⟩⟩ : r false ×ˢ I) = z :=
      Subtype.ext (Prod.ext hb rfl)
    rw [hz'] at hv
    have hv' : x = C ⟨((q : V2),z.val.2),q.property,z.property.2⟩ := by
      apply Subtype.ext
      simpa only [z,D.apply_symm_apply] using hv
    have ht : T (H.symm x) = ⟨((q : V2),z.val.2),q.property,z.property.2⟩ := by
      apply C.injective
      simpa only [C, Homeomorph.trans_apply, T.symm_apply_apply, H.apply_symm_apply]
        using hv'
    exact congrArg (fun w : Q ×ˢ I => w.val.2) ht
  refine ⟨D.symm, hD.symm, ?_, ?_⟩
  · intro i x
    have hm := hmark i (T (H.symm x))
    simp only [C, Homeomorph.trans_apply, T.symm_apply_apply, H.apply_symm_apply] at hm
    rw [aae] at hm
    exact hm.trans (and_iff_right (D.symm x).property.1).symm
  · intro x
    exact (aae x).symm.trans (ju (H.symm x))
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY
open PoincareMT.aY.dO
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
theorem aavS
    {E X ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] [TopologicalSpace X] [T2Space X] [Finite κ]
    {e : ι → OpenPartialHomeomorph X V3}
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (K : SimplicialComplex ℝ E) (g : E → X) (hgi : InjOn g K.space)
    {s : Finset E} (hs : s ∈ K.faces) (hs3 : s.card = 3)
    (Q : OpenPartialHomeomorph X V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (A : E →ᴬ[ℝ] V3)
    (hmap : MapsTo g (convexHull ℝ (s : Set E)) Q.source)
    (hA : EqOn (Q ∘ g) A (convexHull ℝ (s : Set E)))
    (G : SimplicialComplex ℝ V3) (hG : G.faces.Finite)
    (hGT : G.space ⊆ convexHull ℝ (A '' (s : Set E)) ∩ Q.target)
    (ccT : Q.symm '' G.space = (⋃ i, S i) ∩
      (g '' convexHull ℝ (s : Set E)))
    (hdim : ∀ a ∈ G.faces, a.card ≤ 2)
    (hinterior : ∀ v : G.vertices,
      (v : V3) ∈ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))) →
        (G.lJ.pZ.neighborSet v).ncard = 2)
    (ayC : ∀ v : G.vertices,
      (v : V3) ∉ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))) →
        (G.lJ.pZ.neighborSet v).ncard = 1)
    (bbo : ∀ w ∈ G.space ∩ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))),
      ∀ V : Set V3, IsOpen V → w ∈ V →
        ∃ B : OpenPartialHomeomorph V3 C3,
          w ∈ B.source ∧ B.source ⊆ V ∧ B w = 0 ∧
          k7 B B.source ∧
          k7 B.symm B.target ∧
          (∀ x ∈ B.source, Q.symm x ∈ ⋃ i, S i ↔ (B x).2 = 0) ∧
          ∀ x ∈ B.source,
            x ∈ convexHull ℝ (A '' (s : Set E)) ↔ (B x).1.1 = 0)
    (C : G.lJ.pZ.ConnectedComponent)
    {n : ℕ} (L : Polygon V3 (n + 3))
    (hL : L.vH) (hLi : Function.Injective L)
    (hLC : L.boundary ℝ = C.toSimpleGraph.akK (fun v => (v.val : V3)))
    (cLL : L.boundary ℝ ⊆ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))))
    (i : κ) {m : ℕ} (R : Polygon V3 (m + 3))
    (hR : R.vH) (hRi : Function.Injective R)
    {d : Set V3} (hd : c8 P2 d (R.boundary ℝ))
    (hdS : d ⊆ sphere (0 : V3) 1)
    (aNN : (sS i).map '' R.boundary ℝ = Q.symm '' L.boundary ℝ)
    {O : Set X} (hO : IsOpen O) (hrO : Q.symm '' L.boundary ℝ ⊆ O)
    {D : Set V3} (hD : c8 P2 D (L.boundary ℝ))
    (hDT : D ⊆ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))))
    (eBM : (Q.symm '' D) ∩ (⋃ j, S j) = Q.symm '' L.boundary ℝ)
    (hDO : Q.symm '' D ⊆ O) :
    ∃ (H : V3 →ᴬ[ℝ] ℝ) (l : ℕ) (sigma : C3 → V3),
      H.linear ≠ 0 ∧
      (∀ x, H x = 0 ↔ x ∈ affineSpan ℝ (A '' (s : Set E))) ∧
      fF sigma (oN ×ˢ Icc (0 : ℝ) (l + 3)) ∧
      MapsTo sigma (oN ×ˢ Icc (0 : ℝ) (l + 3))
        (Q.target ∩ Q.symm ⁻¹' O) ∧
      L.boundary ℝ ⊆ interior (sigma '' (oN ×ˢ Icc (0 : ℝ) (l + 3))) ∧
      (∀ x : ↥(oN ×ˢ Icc (0 : ℝ) (l + 3)),
        sigma x ∈ convexHull ℝ (A '' (s : Set E)) ↔ (x : C3).1 ∈ alP 0) ∧
      (∀ x : ↥(oN ×ˢ Icc (0 : ℝ) (l + 3)),
        Q.symm (sigma x) ∈ ⋃ j, S j ↔ (x : C3).1 ∈ alP 1) ∧
      (∀ x : ↥(oN ×ˢ Icc (0 : ℝ) (l + 3)),
        Q.symm (sigma x) ∈ S i ↔ (x : C3).1 ∈ alP 1) ∧
      (∀ x : ↥(oN ×ˢ Icc (0 : ℝ) (l + 3)),
        sigma x ∈ L.boundary ℝ ↔ (x : C3).1 = (0, 0)) ∧
      (fun t : ℝ => sigma ((0, 0), t)) '' Icc (0 : ℝ) (l + 3) = L.boundary ℝ ∧
      (∀ x y : ↥(oN ×ˢ Icc (0 : ℝ) (l + 3)),
        sigma x = sigma y ↔ (x : C3).1 = (y : C3).1 ∧
          ((x : C3).2 = (y : C3).2 ∨
            ((x : C3).2 = 0 ∧ (y : C3).2 = l + 3) ∨
            ((y : C3).2 = 0 ∧ (x : C3).2 = l + 3))) ∧
      (∀ j, j ≠ i → Disjoint
        (Q.symm '' (sigma '' (oN ×ˢ Icc (0 : ℝ) (l + 3)))) (S j)) ∧
      (∀ x ∈ oN ×ˢ Icc (0 : ℝ) (l + 3),
        H (sigma x) = 0 ↔ x.1.1 = 0) ∧
      (((∀ x ∈ oN ×ˢ Icc (0 : ℝ) (l + 3),
          0 < x.1.1 → 0 < H (sigma x)) ∧
        (∀ x ∈ oN ×ˢ Icc (0 : ℝ) (l + 3),
          x.1.1 < 0 → H (sigma x) < 0)) ∨
       ((∀ x ∈ oN ×ˢ Icc (0 : ℝ) (l + 3),
          0 < x.1.1 → H (sigma x) < 0) ∧
        (∀ x ∈ oN ×ˢ Icc (0 : ℝ) (l + 3),
          x.1.1 < 0 → 0 < H (sigma x)))) ∧
      ∃ caps : Bool → Set V3,
        (∀ b, c8 P2 (caps b)
          ((fun t => sigma ((if b then 1 / 4 else -1 / 4, 0), t)) '' Icc 0 (l + 3)) ∧
          caps b ⊆ Q.target ∧ Q.symm '' caps b ⊆ O ∧
          (Q.symm '' caps b) ∩ (⋃ j, S j) =
            Q.symm '' ((fun t => sigma ((if b then 1 / 4 else -1 / 4, 0), t)) ''
              Icc 0 (l + 3)) ∧
          Disjoint (caps b) (convexHull ℝ (A '' (s : Set E)))) ∧
        Disjoint (caps true) (caps false) ∧
        Disjoint (Q.symm '' caps true) (Q.symm '' caps false) ∧
        ∃ B bd : Set V3, c8 C3 B bd ∧ D ⊆ interior B ∧
          B ⊆ Q.target ∩ Q.symm ⁻¹' O ∧
          sigma '' (oN ×ˢ Icc (0 : ℝ) (l + 3)) ⊆ interior B ∧
          (∀ b, caps b ⊆ interior B) ∧
          let rE := (fun z : P2 => sigma ((z.1, 0), z.2)) ''
            (Icc (-1 / 4 : ℝ) (1 / 4) ×ˢ Icc (0 : ℝ) (l + 3))
          let boundary := rE ∪ (caps true ∪ caps false)
          ∃ region : Set V3, c8 C3 region boundary ∧
            region ⊆ interior B ∧ frontier region = boundary ∧
            frontier region ∩ (Q.symm ⁻¹' (⋃ j, S j)) = rE ∧
            Q.symm '' region ⊆ O := by
  obtain ⟨H, l, sigma, hH, adH, aUT, bpw, hInt, dgf, a4l,
      dte, aIK, a5l, bYF, cDT, hzero, ao6, caps, adJ,
      efj, f6e, B, bd, hB, hDB, hBV, iND, iNE⟩ :=
    aasx S sS hdis K g hgi hs hs3 Q hQ A
      hmap hA G hG hGT ccT hdim hinterior ayC bbo C L hL hLi
      hLC cLL i R hR hRi hd hdS aNN hO hrO hD hDT eBM hDO
  let M := Q.symm ⁻¹' (⋃ j, S j)
  have aaW : ∀ z ∈ oN ×ˢ Icc (0 : ℝ) (l + 3),
      sigma z ∈ M ↔ z.1.2 = 0 := by
    intro z hz
    exact (a4l ⟨z, hz⟩).trans (bBn z.1 hz.1 1)
  have b2Q (b : Bool) : caps b ∩ M =
      (fun t => sigma ((if b then 1 / 4 else -1 / 4, 0), t)) '' Icc 0 (l + 3) := by
    apply Subset.antisymm
    · intro x hx
      have hp := (adJ b).2.2.2.1.subset ⟨⟨x, hx.1, rfl⟩, hx.2⟩
      obtain ⟨y, hy, hyx⟩ := hp
      have heq : y = x := Q.symm.injOn ((adJ b).2.1 ((adJ b).1.1 hy))
        ((adJ b).2.1 hx.1) hyx
      exact heq ▸ hy
    · intro x hx
      exact ⟨(adJ b).1.1 hx, ((adJ b).2.2.2.1.symm.subset ⟨x, hx, rfl⟩).2⟩
  obtain ⟨_, _, region, ccV, e0P, iNF, iNG⟩ :=
    qPy (by simp : Module.finrank ℝ V3 = 3)
      (by positivity : (0 : ℝ) < l + 3) sigma aUT
      (by intro x hx y hy; simpa only [and_comm] using bYF ⟨x, hx⟩ ⟨y, hy⟩)
      aaW caps (fun b => (adJ b).1) b2Q efj hB iND iNE
  refine ⟨H, l, sigma, hH, adH, aUT, bpw, hInt, dgf, a4l,
    dte, aIK, a5l, bYF, cDT, hzero, ao6, caps, adJ,
    efj, f6e, B, bd, hB, hDB, hBV, iND, iNE,
    region, ccV, e0P, iNF, iNG, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (hBV (interior_subset (e0P hx))).2
end PoincareMT.aY
end
section
open Set Geometry wZ
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Ann" => m9 8 1
theorem aaST
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3}
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (hcover : ∀ y, ∃ i, y ∈ (e i).source)
    {D r : Set P2} (hD : c8 P2 D r)
    {f : P2 → X} (hf : e5 e f D) (hfi : InjOn f D)
    (H : X ≃ₜ X)
    (hH : ∀ i j, (e i).symm.trans (H.toOpenPartialHomeomorph.trans (e j)) ∈
      jz V3)
    (ake : H '' (f '' D) ⊆ (f '' D) \ (f '' r)) :
    ∃ a : P2 → X,
      e5 e a Ann ∧ InjOn a Ann ∧
      a '' Ann = (f '' D) \ (H '' (f '' (D \ r))) ∧
      (∀ x ∈ Ann, a x ∈ f '' r ↔ depth 8 x = -1) ∧
      (∀ x ∈ Ann, a x ∈ H '' (f '' r) ↔ depth 8 x = 1) := by
  obtain ⟨q,_,hqi,abR,hqD,ere,bg8,aaTf⟩ :=
    aaTg he hcover hD hf hfi H hH ake
  let I := q '' D
  have hID : I ⊆ D := hqD.trans interior_subset
  have aCe : frontier I = q '' r := ere.aGR rfl
  have fuj : c8 P2 I (frontier I) := aCe.symm ▸ ere
  have ee5 : c8 P2 D (frontier D) :=
    (hD.aGR rfl).symm ▸ hD
  obtain ⟨B,hB,hBo,hBi⟩ := dO.dYu fuj ee5 hqD
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (2 : ℝ)*1 < 8)
  obtain ⟨k,hk,hkv⟩ := hB
  have hkN (x : P2) (hx : x ∈ Ann) : k x ∈ D \ interior I := by
    rw [←hkv ⟨x,hx⟩]
    exact (B ⟨x,hx⟩).property
  have hki : InjOn k Ann := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (B.injective (Subtype.ext
      ((hkv ⟨x,hx⟩).trans (hxy.trans (hkv ⟨y,hy⟩).symm))))
  have aMM : k '' Ann = D \ interior I := by
    apply Subset.antisymm (image_subset_iff.mpr hkN)
    intro x hx
    refine ⟨B.symm ⟨x,hx⟩,(B.symm ⟨x,hx⟩).property,?_⟩
    rw [←hkv,B.apply_symm_apply]
  obtain ⟨J,hJ,hJs,aaTh⟩ := hk
  have bhZ : fF k J.space := ⟨J,hJ,rfl,aaTh⟩
  have hfk : e5 e (f ∘ k) Ann := hJs ▸
    hf.afH J hJ bhZ (fun x hx => (hkN x (hJs.subset hx)).1)
  have hinterior : f '' interior I = H '' (f '' (D \ r)) := by
    rw [ere.aYn rfl,←hqi.image_sdiff_subset hD.1,
      image_image,image_image]
    exact image_congr (fun x hx => abR x hx.1)
  have hmem (z : P2) (hz : z ∈ D) {T : Set P2} (hTD : T ⊆ D) :
      f z ∈ f '' T ↔ z ∈ T := by
    constructor
    · rintro ⟨x,hx,hxz⟩
      exact hfi (hTD hx) hz hxz ▸ hx
    · exact fun h => mem_image_of_mem _ h
  refine ⟨f ∘ k,hfk,hfi.comp hki (fun x hx => (hkN x hx).1),?_,?_,?_⟩
  · calc
      (f ∘ k) '' Ann = f '' (k '' Ann) := (image_image f k Ann).symm
      _ = (f '' D) \ (H '' (f '' (D \ r))) := by
        rw [aMM,hfi.image_sdiff_subset (interior_subset.trans hID),hinterior]
  · intro x hx
    have hmark := hBo ⟨x,hx⟩
    rw [hkv,hD.aGR rfl] at hmark
    exact (hmem (k x) (hkN x hx).1 hD.1).trans hmark.symm
  · intro x hx
    have hmark := hBi ⟨x,hx⟩
    rw [hkv,aCe] at hmark
    rw [←aaTf]
    exact (hmem (k x) (hkN x hx).1 ((image_mono hD.1).trans hID)).trans hmark.symm
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Sphere" => sphere (0 : V3) 1
theorem oG.aaRu
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {S : Set X}
    (s : oG e S)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (hcover : ∀ y, ∃ i, y ∈ (e i).source)
    {D r : Set P2} (hD : c8 P2 D r)
    {f : P2 → X} (hf : e5 e f D) (hfi : InjOn f D)
    {F : Set X} (hF : IsClosed F) (oL : (f '' D) ∪ F = S)
    (hinter : (f '' D) ∩ F = f '' r) (hrne : (f '' r).Nonempty)
    (H : X ≃ₜ X)
    (hH : ∀ i j, (e i).symm.trans (H.toOpenPartialHomeomorph.trans (e j)) ∈
      jz V3)
    (ake : H '' (f '' D) ⊆ (f '' D) \ (f '' r))
    (d : Fin 2 → Set V3) {q : Set V3}
    (hd : ∀ i, c8 P2 (d i) q)
    (dXO : d 0 ∪ d 1 = Sphere) (eBS : d 0 ∩ d 1 = q)
    (lW : s.map '' q = H '' (f '' r)) (b : Fin 2)
    (kO : Disjoint (f '' r) (s.map '' d b.rev)) :
    H '' (f '' D) = s.map '' d b.rev ∧
      (s.map '' d b) ∩ (f '' D) = (f '' D) \ (H '' (f '' (D \ r))) := by
  classical
  have hdS (i : Fin 2) : d i ⊆ Sphere := by
    fin_cases i
    · exact subset_union_left.trans dXO.subset
    · exact subset_union_right.trans dXO.subset
  have hsS : s.map '' Sphere = S := by
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      rw [s.map_eq ⟨x,hx⟩]
      exact (s.parametrization ⟨x,hx⟩).property
    · intro y hy
      obtain ⟨x,hx⟩ := s.parametrization.surjective ⟨y,hy⟩
      exact ⟨x,x.property,(s.map_eq x).trans (congrArg Subtype.val hx)⟩
  have hsi : InjOn s.map Sphere := by
    intro x hx y hy hxy
    rw [s.map_eq ⟨x,hx⟩,s.map_eq ⟨y,hy⟩] at hxy
    exact congrArg Subtype.val (s.parametrization.injective (Subtype.ext hxy))
  have lbU : s.map '' d b.rev ⊆ S := (image_mono (hdS _)).trans hsS.subset
  have aaSm := (hd b.rev).isConnected.image s.map
    (s.afd.continuousOn.mono (hdS _))
  have aaSn := (hD.isCompact.image_of_continuousOn hf.continuousOn).isClosed
  have hsplit := isPreconnected_iff_subset_of_disjoint_closed.mp aaSm.isPreconnected
    (f '' D) F aaSn hF (lbU.trans oL.symm.subset)
    (by rw [hinter,inter_comm,disjoint_iff_inter_eq_empty.mp kO])
  have aaSo : s.map '' d b.rev ⊆ f '' D := by
    rcases hsplit with h | h
    · exact h
    · obtain ⟨x,hxr⟩ := hrne
      have hHx : H x ∈ s.map '' d b.rev :=
        image_mono (hd b.rev).1 (lW.symm.subset (mem_image_of_mem H hxr))
      have hn := ake (mem_image_of_mem H (image_mono hD.1 hxr))
      exact (hn.2 (hinter.subset ⟨hn.1,h hHx⟩)).elim
  obtain ⟨J,_,hJ,hJs,_,_⟩ := hD.aN8
  have hHf : e5 e (H ∘ f) D :=
    hJs ▸ (hJs.symm ▸ hf).cwp J hJ H hcover hH
  have qXd : InjOn (H ∘ f) D := fun x hx y hy h => hfi hx hy (H.injective h)
  obtain ⟨L,_,hL,hLs,_,_⟩ := (hd b.rev).aN8
  have aaSp : e5 e s.map (d b.rev) :=
    hLs ▸ s.afd.restrict_finite L hL (hLs.subset.trans (hdS _))
  have heq : H '' (f '' D) = s.map '' d b.rev := by
    rw [←image_comp]
    exact aaSq he hD hD (hd b.rev) hf hfi
      hHf qXd aaSp (hsi.mono (hdS _))
      (by simpa only [image_comp] using ake.trans sdiff_subset) aaSo
      (by simpa only [image_comp] using lW.symm)
  have aaSr : (s.map '' d b) ∪ (s.map '' d b.rev) = S := by
    rw [←image_union]
    have h : d b ∪ d b.rev = Sphere := by
      fin_cases b
      · exact dXO
      · simpa [union_comm] using dXO
    rw [h,hsS]
  have qXe : (s.map '' d b) ∩ (s.map '' d b.rev) = H '' (f '' r) := by
    rw [←hsi.image_inter (hdS b) (hdS b.rev)]
    have h : d b ∩ d b.rev = q := by
      fin_cases b
      · exact eBS
      · simpa [inter_comm] using eBS
    rw [h,lW]
  have hdiff : H '' (f '' (D \ r)) = (H '' (f '' D)) \ (H '' (f '' r)) := by
    rw [←image_comp,←image_comp,←image_comp]
    simpa only [inter_eq_right.mpr hD.1] using (qXd.image_sdiff (t := r))
  refine ⟨heq,?_⟩
  rw [hdiff,heq]
  ext x
  constructor
  · rintro ⟨cv3,hxf⟩
    exact ⟨hxf,fun hx => hx.2 (qXe.subset ⟨cv3,hx.1⟩)⟩
  · rintro ⟨hxf,hxn⟩
    have hxS := oL.subset (Or.inl hxf)
    rcases aaSr.symm.subset hxS with hret | abZ
    · exact ⟨hret,hxf⟩
    · have hxr : x ∈ H '' (f '' r) := by
        by_contra hn
        exact hxn ⟨abZ,hn⟩
      exact ⟨(qXe.symm.subset hxr).1,hxf⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
variable {X ι : Type*} [Qb X] [T2Space X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
theorem uY.ab18
    (P : uY e R j) (hR : Qc R) (hI : alo e R)
    (hopen : IsOpen ((Subtype.val : R → X) ⁻¹' P.acw)) :
    alo e P.vY := by
  refine ⟨P.efY hR hI.1 hopen, ?_⟩
  intro S hSK hs
  obtain ⟨B, hBR, ⟨b⟩⟩ := hI.2 S (hSK.trans (interior_mono sdiff_subset)) hs
  exact ⟨B, P.rqv b hBR hSK, ⟨b⟩⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
variable {X ι : Type*} [Qb X] [T2Space X] [CompactSpace X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
theorem uY.rqj
    (P : uY e R j) (hR : Qc R) (he : j3 e R)
    (hopen : IsOpen ((Subtype.val : R → X) ⁻¹' P.acw))
    {U : Set X} (hU : IsOpen U) (hSU : P.wR ⊆ U)
    {old : X → ℝ} (hoc : Qe old)
    (ho : ∀ i, k7 (old ∘ (e i).symm) (e i).target)
    (hpos : ∀ x, x ∈ interior R ↔ 0 < old x)
    (hzero : ∀ x, x ∈ frontier R ↔ old x = 0)
    {r : ℝ} (hr : 0 < r) (hbound : ∀ x, |old x| ≤ r) :
    ∃ (g : X → ℝ) (N : Set X), Qc N ∧ j3 e N ∧
      P.wR ⊆ interior N ∧ N ⊆ U ∧ Qe g ∧
      (∀ i, k7 (g ∘ (e i).symm) (e i).target) ∧
      EqOn g old (interior N)ᶜ ∧ (∀ x, |g x| ≤ r) ∧
      (∀ x, x ∈ interior P.vY ↔ 0 < g x) ∧
      (∀ x, x ∉ P.vY ↔ g x < 0) ∧
      g ⁻¹' {0} = (frontier R \ P.acw) ∪ P.agy := by
  obtain ⟨hK, hint, cW, adq, _, _⟩ := P.a9y hR hopen
  have heK := P.efY hR he hopen
  obtain ⟨f, hfc, hf, hsign⟩ := heK.rqk hK
    isOpen_interior.isClosed_compl.isCompact
  obtain ⟨N, hN, hSN, hNU, kF⟩ :=
    OpenPartialHomeomorph.dfX e he.compatible he.cover
      (P.brI (by norm_num : (1 / 2 : ℝ) ≤ 1)) hU hSU
  have heN : j3 e N := ⟨he.cover, he.compatible, hN.isClosed, kF⟩
  have hUC : P.acw ⊆ P.wR :=
    image_mono (prod_mono subset_rfl Ioo_subset_Icc_self)
  have hEC : P.agy ⊆ P.wR := adq.symm.subset.trans inter_subset_left
  have hnot (x : X) (hx : x ∈ (interior N)ᶜ) : x ∉ P.wR :=
    fun h => hx (hSN h)
  have dVK (x : X) (hx : x ∈ (interior N)ᶜ) :
      x ∈ interior P.vY ↔ x ∈ interior R := by
    rw [hint]
    exact and_iff_left (hnot x hx)
  have c9G (x : X) (hx : x ∈ (interior N)ᶜ) :
      x ∈ frontier P.vY ↔ x ∈ frontier R := by
    rw [cW]
    constructor
    · rintro (⟨h, _⟩ | h)
      · exact h
      · exact (hnot x hx (hEC h)).elim
    · exact fun h => Or.inl ⟨h, fun hs => hnot x hx (hUC hs)⟩
  obtain ⟨g, hgc, hg, heq, dvs⟩ := heN.dHL.kpy
    isOpen_interior.isClosed_compl.isCompact hfc hoc hf ho
    (fun x hx => (hpos x).symm.trans ((dVK x hx).symm.trans (hsign x).2.2.1))
    (fun x hx => (hzero x).symm.trans ((c9G x hx).symm.trans (hsign x).2.1))
    hr (fun x _ => hbound x)
  refine ⟨g, N, hN, heN, hSN, hNU, hgc, hg, heq,
    fun x => (dvs x).1, fun x => (hsign x).2.2.1.trans (dvs x).2.1.symm,
    fun x => (hsign x).2.2.2.trans (dvs x).2.2.2.symm, ?_⟩
  ext x
  change g x = 0 ↔ x ∈ (frontier R \ P.acw) ∪ P.agy
  exact (dvs x).2.2.1.trans ((hsign x).2.1.symm.trans (Set.ext_iff.mp cW x))
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
theorem rse
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {N B S U : Set X}
    (hN : Qc N) (cW : frontier N = (N ∩ B) ∪ (S ∪ U))
    (hdisj : Disjoint S U) {j : V2 → X} (P : uY e N j)
    (hopen : IsOpen ((Subtype.val : N → X) ⁻¹' P.acw))
    (hPB : MapsTo P.map (D ×ˢ I) Bᶜ)
    (kH : ∀ z ∈ D ×ˢ I, P.map z ∈ frontier N → P.map z ∈ S) :
    frontier P.vY =
      (P.vY ∩ B) ∪ ((S \ P.acw) ∪ P.agy) ∪ U ∧
      P.vY ∩ B = N ∩ B := by
  obtain ⟨_, _, bUH, _, _, _⟩ := P.a9y hN hopen
  have hB (x : X) : x ∈ B → x ∉ P.acw := by
    intro hx
    rintro ⟨z, hz, rfl⟩
    exact hPB ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩ hx
  have hU (x : X) : x ∈ U → x ∉ P.acw := by
    intro hx
    rintro ⟨z, hz, rfl⟩
    have aP5 : z ∈ D ×ˢ I := ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
    exact disjoint_left.mp hdisj
      (kH z aP5 (cW.symm.subset (Or.inr (Or.inr hx)))) hx
  constructor
  · rw [bUH, cW]
    ext x
    change ((((x ∈ N ∧ x ∈ B) ∨ (x ∈ S ∨ x ∈ U)) ∧ x ∉ P.acw) ∨
        x ∈ P.agy) ↔
      (((x ∈ N ∧ x ∉ P.acw) ∧ x ∈ B) ∨
        ((x ∈ S ∧ x ∉ P.acw) ∨ x ∈ P.agy)) ∨ x ∈ U
    have := hB x
    have := hU x
    tauto
  · ext x
    change ((x ∈ N ∧ x ∉ P.acw) ∧ x ∈ B) ↔ x ∈ N ∧ x ∈ B
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hB x h.2⟩, h.2⟩⟩
theorem rsh
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {N S bnq fym cWU : Set X}
    (hN : Qc N) (he : j3 e N) (hS : S ⊆ frontier N)
    {j : V2 → X} (P : uY e N j)
    (hopen : IsOpen ((Subtype.val : N → X) ⁻¹' P.acw))
    (kH : ∀ z ∈ D ×ˢ I, P.map z ∈ frontier N → P.map z ∈ S)
    (hnew : bnq = (S \ P.acw) ∪ P.agy) (knY : bnq ⊆ cWU)
    (rim : C(Q, S)) (lW : ∀ u : Q, (rim u : X) = j u)
    (anv : FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (dO.acZ.map rim.continuous)) ≠ 1)
    (a8r : arQ e fym S)
    (aLy : arQ e cWU bnq) :
    aLy.complexity < a8r.complexity := by
  let U := interior N ∪ S
  have j8 : U ∩ frontier N = S := by
    ext x
    constructor
    · rintro ⟨hx | hx, hxf⟩
      · exact (disjoint_left.mp disjoint_interior_frontier hx hxf).elim
      · exact hx
    · exact fun hx => ⟨Or.inr hx, hS hx⟩
  have cQ : MapsTo P.map (D ×ˢ I) U := by
    intro z hz
    by_cases hzf : P.map z ∈ frontier N
    · exact Or.inr (kH z hz hzf)
    · exact Or.inl ((mem_interior_iff_notMem_frontier (P.inside hz)).mpr hzf)
  have aor : S ∪ P.wR ⊆ N := by
    apply union_subset (hS.trans he.closed.frontier_subset)
    rintro _ ⟨z, hz, rfl⟩
    exact P.inside ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  exact P.kpB j8 cQ
    (P.f5G he.closed (by norm_num : (1 / 2 : ℝ) ≤ 1) hopen)
    hnew he hN aor knY rim lW anv a8r aLy
end PoincareMT.aY.uY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Q0" => afz.trans ahg
private instance : Fact (0 < p) := ⟨by norm_num⟩
theorem ab8g
    {ι : Type*} (e : ι → Qa X0 V3) (phi : C(H0, H0))
    {R : Set X0} (hI : alo e R)
    {u v a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < p)
    {theta theta' : C0}
    (hpair : (theta = (a : C0) ∧ theta' = (b : C0)) ∨
      (theta = (b : C0) ∧ theta' = (a : C0)))
    (heN : j3 e (R ∩ wM phi ⁻¹'
      AddCircle.nV p u v))
    (cW : frontier (R ∩ wM phi ⁻¹'
      AddCircle.nV p u v) =
      ((R ∩ wM phi ⁻¹' AddCircle.nV p u v) ∩
        frontier R) ∪
      ((R ∩ wM phi ⁻¹' {theta}) ∪
        (R ∩ wM phi ⁻¹' {theta'})))
    (bFz : ∀ x : ↥(R ∩ wM phi ⁻¹' {theta}),
      IsCyclic (Qh ↥(R ∩ wM phi ⁻¹' {theta}) x))
    {S U : Set X0} (hSne : S.Nonempty)
    (hS : S ⊆ R ∩ wM phi ⁻¹' {theta})
    (xO : ∀ x ∈ S,
      connectedComponentIn (R ∩ wM phi ⁻¹' {theta}) x = S)
    (lW : Disjoint S (frontier R)) (hU : IsOpen U) (hSU : S ⊆ U) :
    ∃ D D' S' : Set X0, Nonempty (adW e D S) ∧
      Nonempty (adW e D' S') ∧ Qc D ∧ Qc D' ∧
      D' ⊆ interior R ∧ D ⊆ interior D' ∧ S ⊆ interior D' ∧ D' ⊆ D ∪ U ∧ S' ⊆ U ∧
      ∃ lower upper : ℝ, 0 < lower ∧ lower ≤ upper ∧ upper < p ∧
        a ∉ Icc lower upper ∧ b ∉ Icc lower upper ∧
        wM phi '' S' = AddCircle.nV p lower upper := by
  classical
  let : TopologicalSpace.MetrizableSpace X0 := (Q0).isEmbedding.metrizableSpace
  let : MetricSpace X0 := TopologicalSpace.metrizableSpaceMetric X0
  let q := wM phi
  let N := R ∩ q ⁻¹' AddCircle.nV p u v
  let F := R ∩ q ⁻¹' {theta}
  let F' := R ∩ q ⁻¹' {theta'}
  have hR : Qc R :=
    a09.of_isClosed_subset hI.1.closed (subset_univ _)
  have hN : Qc N := hR.inter_right
    ((AddCircle.br5 p u v).isClosed.preimage q.continuous)
  have bnf : (a : C0) ≠ (b : C0) := by
    intro h
    exact hab.ne ((AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0)
      (show a ∈ Ico 0 (0 + p) by constructor <;> linarith)
      (show b ∈ Ico 0 (0 + p) by constructor <;> linarith)).mp h)
  have hne : theta ≠ theta' := by
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact bnf
    · exact bnf.symm
  have aVG : S ⊆ interior R := by
    intro x hx
    by_contra hn
    apply disjoint_left.mp lW hx
    rw [hI.1.closed.frontier_eq]
    exact ⟨(hS hx).1, hn⟩
  obtain ⟨sph⟩ := ab8h e phi hR heN
    cW hne hSne hS xO lW bFz
  obtain ⟨D, bhY, blO, ⟨ball⟩⟩ :=
    hI.kpq aVG ⟨sph⟩
  have hSF : S ⊆ frontier N := fun x hx =>
    cW.symm.subset (Or.inr (Or.inl (hS hx)))
  have bg0 : N.Nonempty := by
    obtain ⟨x, hx⟩ := hSne
    exact ⟨x, heN.closed.frontier_subset (hSF hx)⟩
  obtain ⟨s, f, m0H, i0U, aHC, g, naF, _, _, _, _, ik7, _⟩ :=
    heN.eiY hN bg0
  let : LocallyPathConnectedSpace i0U.space :=
    i0U.locallyPathConnectedSpace_of_finite ik7
  let : LocallyPathConnectedSpace (frontier N) :=
    naF.isQuotientMap.locallyPathConnectedSpace
  have hF : IsClosed F := hI.1.closed.inter (isClosed_singleton.preimage q.continuous)
  have hF' : IsClosed F' := hI.1.closed.inter (isClosed_singleton.preimage q.continuous)
  let G := (N ∩ frontier R) ∪ F'
  have hG : IsClosed G := (heN.closed.inter isClosed_frontier).union hF'
  have hsplit : frontier N = F ∪ G := by
    rw [show frontier N = (N ∩ frontier R) ∪ (F ∪ F') from cW]
    ext x
    simp only [G, mem_union]
    tauto
  have hdis : Disjoint S G := by
    apply disjoint_left.mpr
    intro x hx hxG
    rcases hxG with ajL | bcD
    · exact disjoint_left.mp lW hx ajL.2
    · exact hne ((hS hx).2.symm.trans bcD.2)
  have oL := naG hF hG hsplit hS xO hdis
  obtain ⟨x0, hx0⟩ := hSne
  have hSo : IsOpen ((Subtype.val : frontier N → X0) ⁻¹' S) := by
    rw [← oL x0 hx0, connectedComponentIn_eq_image (hSF hx0),
      preimage_image_eq _ Subtype.val_injective]
    exact isOpen_connectedComponent
  obtain ⟨V, hV, hVS⟩ := isOpen_induced_iff.mp hSo
  have d4H (x : X0) (hx : x ∈ frontier N) : x ∈ V ↔ x ∈ S :=
    Iff.of_eq (congrArg
      (fun A : Set (frontier N) => (⟨x, hx⟩ : frontier N) ∈ A) hVS)
  let chart := AddCircle.openPartialHomeomorphCoe p (0 : ℝ)
  let W : Set X0 := V ∩ (U ∩ (interior R ∩ q ⁻¹' chart.target))
  have hW : IsOpen W := hV.inter (hU.inter
    (isOpen_interior.inter (chart.open_target.preimage q.continuous)))
  have haT : (a : C0) ∈ chart.target := chart.map_source (by
    change 0 < a ∧ a < 0 + p
    exact ⟨ha, by linarith⟩)
  have hbT : (b : C0) ∈ chart.target := chart.map_source (by
    change 0 < b ∧ b < 0 + p
    exact ⟨ha.trans hab, by linarith⟩)
  have ct4 : theta ∈ chart.target := by
    rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact haT
    · exact hbT
  have hSW : S ⊆ W := by
    intro x hx
    refine ⟨(d4H x (hSF hx)).mpr hx, hSU hx, aVG hx, ?_⟩
    change q x ∈ chart.target
    rw [show q x = theta from (hS hx).2]
    exact ct4
  have j8 (x : X0) (hx : x ∈ W) : x ∈ frontier N ↔ x ∈ S :=
    ⟨fun hxf => (d4H x hxf).mp hx.1, fun hxS => hSF hxS⟩
  obtain ⟨t, K, HB, c, r, hK, hr, a9N, hc, hi, hbase, hmaps, hf, hopen, _⟩ :=
    sph.m8T hR hI.1 heN aVG hW hSW j8
  have hsub : K.space ×ˢ Icc (-r) r ⊆ K.space ×ˢ Icc (-1 : ℝ) 1 := by
    intro z hz
    exact ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  obtain ⟨J, hJ, hJs⟩ := K.bJ0 hK (by linarith : -r < r)
  have bAO : e5 e c (K.space ×ˢ Icc (-r) r) :=
    hJs ▸ hc.restrict_finite J hJ (hJs.subset.trans hsub)
  have e1C : Topology.IsEmbedding
      (fun z : (K.space ×ˢ Icc (-r) r : Set ((t → ℝ × V3) × ℝ)) => c z) :=
    hi.comp (Topology.IsEmbedding.subtypeVal.codRestrict _ (fun z => hsub z.property))
  obtain ⟨level, oW, iZP, D', ⟨cjs⟩, eCn, eCo⟩ :=
    ball.iPh sph hI.1.cover hI.1.compatible K hK HB c hr
      bAO e1C hbase (hopen r hr le_rfl)
  let S' : Set X0 := c '' (K.space ×ˢ {level})
  have cV4 : level ∈ Icc (-r) r := by
    rcases oW with rfl | rfl <;> constructor <;> linarith
  have e4Q : S' ⊆ c '' (K.space ×ˢ Icc (-r) r) :=
    image_mono (prod_mono Subset.rfl (singleton_subset_iff.mpr cV4))
  have cRK : c '' (K.space ×ˢ Icc (-r) r) ⊆ W := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hmaps hz).1
  have e4R : c '' (K.space ×ˢ Icc (-r) r) ⊆ interior R := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hmaps hz).2
  have eny : S' ⊆ W := e4Q.trans cRK
  have fyc : Disjoint S' (frontier N) := by
    apply disjoint_left.mpr
    rintro x ⟨z, hz, rfl⟩ ag8
    have hzt : z.2 = level := hz.2
    exact iZP (hzt.symm.trans ((hf z ⟨hz.1, hzt.symm ▸ cV4⟩).mp ag8))
  have aQt : (R ∩ q ⁻¹' {(a : C0)}) ∪ (R ∩ q ⁻¹' {(b : C0)}) = F ∪ F' := by
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact union_comm _ _
  have hmarked : (R ∩ q ⁻¹' {(a : C0)}) ∪ (R ∩ q ⁻¹' {(b : C0)}) ⊆ frontier N := by
    rw [aQt, show frontier N = (N ∩ frontier R) ∪ (F ∪ F') from cW]
    exact subset_union_right
  have kO (x : X0) (hx : x ∈ S') : q x ≠ (a : C0) ∧ q x ≠ (b : C0) := by
    have hxR : x ∈ R := interior_subset (e4R (e4Q hx))
    exact ⟨fun heq => disjoint_left.mp fyc hx (hmarked (Or.inl ⟨hxR, heq⟩)),
      fun heq => disjoint_left.mp fyc hx (hmarked (Or.inr ⟨hxR, heq⟩))⟩
  obtain ⟨iZQ⟩ := cjs.dYb
  have iZR : Qc S' := cjs.isCompact.of_isClosed_subset
    (by change IsClosed (c '' (K.space ×ˢ {level}))
        rw [← cjs.frontier_eq]
        exact isClosed_frontier) cjs.aoY
  have afn := AddCircle.m8R p iZR
    iZQ.isConnected q q.continuous.continuousOn
    (fun x hx => (eny hx).2.2.2) a b kO
  exact ⟨D, D', S', ⟨ball⟩, ⟨cjs⟩, bhY, cjs.isCompact,
    eCo.trans (union_subset blO e4R), eCn, ball.aoY.trans eCn,
    eCo.trans (union_subset_union_right D (fun x hx => (cRK hx).2.1)),
    (fun x hx => (eny hx).2.1), afn⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "X0" => lY (Fin 0) (Fin 3) afV
theorem j3.rqW
    {ι : Type*} (e : ι → Qa X0 V3)
    {R S : Set X0} (he : j3 e R) (hR : Qc R)
    (hS : S ⊆ frontier R) (x : S)
    (xO : _root_.connectedComponentIn (frontier R) x = S)
    (hnt : Nontrivial (Qh S x))
    (hinj : Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(S, X0)) x)) :
    ∃ C : gYh e R (frontier R), C.surface = S := by
  classical
  let : T2Space X0 :=
    (afz.trans ahg).isEmbedding.t2Space
  have hxF : (x : X0) ∈ frontier R := hS x.property
  obtain ⟨M⟩ := he.gXZ hR
    ⟨x, he.closed.frontier_subset hxF⟩ isClosed_empty isClosed_frontier
    (by simp) (empty_union _).symm ⟨x, hxF⟩
  obtain ⟨i, hxi⟩ := mem_iUnion.mp (M.cover.symm ▸ hxF)
  have hiS : M.components i = S :=
    ((M.component i).2.2.2 x hxi).symm.trans xO
  let y : M.components i := ⟨x, hxi⟩
  have ejO : Nontrivial (Qh (M.components i) y) := by
    subst S
    exact hnt
  have hinj' : Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(M.components i, X0)) y) := by
    subst S
    exact hinj
  have hres := M.ab27 e he.cover he.compatible
    he hR isClosed_empty isClosed_frontier (by simp)
    (empty_union _).symm i y ejO hinj'
  exact ⟨⟨M, i, hres⟩, hiS⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Q0" => afz.trans ahg
open Classical in
theorem rry
    {ι : Type*} (e : ι → OpenPartialHomeomorph X0 V3)
    (phi psi : C(H0, H0)) {R A : Set X0}
    (heR : j3 e R) (hA : IsCompact A) (hAR : A ⊆ interior R)
    (nT : ∀ x ∉ A, q5 psi x = q5 phi x)
    {theta other : C0} (hne : theta ≠ other)
    (hreg : bVg e R phi theta)
    {a b : ℝ}
    (hN : j3 e (R ∩ aau psi ⁻¹' AddCircle.nV p a b))
    (cW : frontier (R ∩ aau psi ⁻¹' AddCircle.nV p a b) =
      ((R ∩ aau psi ⁻¹' AddCircle.nV p a b) ∩ frontier R) ∪
        ((R ∩ aau psi ⁻¹' {theta}) ∪
          (R ∩ aau psi ⁻¹' {other}))) :
    let S := R ∩ aau psi ⁻¹' {theta}
    ∀ x ∈ S, ∃ T : OpenPartialHomeomorph X0 V3,
      x ∈ T.source ∧ (∀ i, (e i).symm.trans T ∈ jz V3) ∧
      ((∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3), ell.contLinear v = 1 ∧
          (∀ y ∈ T.source, y ∈ S ↔ ell (T y) = 0) ∧ Disjoint T.source (frontier R)) ∨
        ∃ (ell height : V3 →ᴬ[ℝ] ℝ) (u v : V3),
          height.contLinear u = 1 ∧ ell.contLinear v = 1 ∧ height.contLinear v = 0 ∧
          (∀ y ∈ T.source, y ∈ S ↔ ell (T y) = 0 ∧ 0 ≤ height (T y)) ∧
          ∀ y ∈ T.source, y ∈ frontier R ↔ height (T y) = 0) := by
  let : T2Space X0 := (Q0).isEmbedding.t2Space
  have hcompact (t : C0) : IsCompact (R ∩ aau psi ⁻¹' {t}) :=
    a09.of_isClosed_subset
      (heR.closed.inter (isClosed_singleton.preimage (aau psi).continuous))
      (subset_univ _)
  have hdis : Disjoint (R ∩ aau psi ⁻¹' {theta})
      (R ∩ aau psi ⁻¹' {other}) := by
    apply disjoint_left.mpr
    intro x hx hy
    exact hne (hx.2.symm.trans hy.2)
  exact kp3 hN isClosed_frontier
    (hcompact other).isClosed cW hdis hA.isClosed
    (disjoint_interior_frontier.mono_left hAR)
    (S := R ∩ aau phi ⁻¹' {theta})
    (by
      intro x hx
      have hq : aau psi x = aau phi x := by
        simp only [bBy, nT x hx]
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, hq])
    (by
      intro x hx
      obtain ⟨T, hxT, lV, ayi⟩ := hreg.gdl x hx.1
      rcases ayi with ⟨_, _, _, _, hdis⟩ | ⟨ell, height, u, v, hu, hv, huv, hS, hB⟩
      · exact (disjoint_left.mp hdis hxT hx.2).elim
      · exact ⟨T, ell, height, u, v, hxT, lV, hu, hv, huv, hS, hB⟩)
theorem naa
    {ι : Type*} (e : ι → OpenPartialHomeomorph X0 V3)
    (phi psi : C(H0, H0)) (auY : (ContinuousMap.id H0).HomotopyRel psi B0)
    {R A : Set X0} (hI : alo e R)
    (hA : IsCompact A) (hAR : A ⊆ interior R)
    (nT : ∀ x ∉ A, q5 psi x = q5 phi x)
    {theta other : C0} (hne : theta ≠ other)
    (hreg : bVg e R phi theta)
    {l r : ℝ}
    (hN : j3 e (R ∩ aau psi ⁻¹' AddCircle.nV p l r))
    (cW : frontier (R ∩ aau psi ⁻¹' AddCircle.nV p l r) =
      ((R ∩ aau psi ⁻¹' AddCircle.nV p l r) ∩ frontier R) ∪
        ((R ∩ aau psi ⁻¹' {theta}) ∪
          (R ∩ aau psi ⁻¹' {other})))
    {c alpha beta d a b : ℝ}
    (aal : c < alpha) (aam : beta < c + p)
    (ha : d < a) (hb : b < d + p)
    (fO : R ⊆ rG psi ⁻¹' AddCircle.nV p alpha beta)
    (kJ : R ⊆ wM psi ⁻¹' AddCircle.nV p a b)
    (hinj : ∀ x : ↥(R ∩ aau psi ⁻¹' {theta}),
      Function.Injective (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ :
          C(↥(R ∩ aau psi ⁻¹' {theta}), X0)) x)) :
    let S := R ∩ aau psi ⁻¹' {theta}
    ∃ (n : ℕ) (T : Fin n → Set X0),
      (⋃ i, T i) = S ∧ Pairwise (fun i j => Disjoint (T i) (T j)) ∧
      ∀ i, IsCompact (T i) ∧ IsPathConnected (T i) ∧
        (∀ x ∈ T i, connectedComponentIn S x = T i) ∧
        ((∃ (H : D ≃ₜ T i) (j : V2 → X0), e5 e j D ∧
          Topology.IsEmbedding (fun z : D => j z) ∧ MapsTo j D R ∧
          (∀ z : D, j z = (H z : X0)) ∧ j '' D = T i ∧
          ∀ z : D, j z ∈ frontier R ↔ (z : V2) ∈ Q) ∨
        (Disjoint (T i) (frontier R) ∧ Nonempty (oG e (T i)) ∧
          ∃ B : Set X0, IsCompact B ∧ B ⊆ interior R ∧
            Nonempty (adW e B (T i)))) := by
  classical
  let : T2Space X0 := (Q0).isEmbedding.t2Space
  let S := R ∩ aau psi ⁻¹' {theta}
  have hS : IsCompact S := a09.of_isClosed_subset
    (hI.1.closed.inter (isClosed_singleton.preimage (aau psi).continuous))
    (subset_univ _)
  have hlocal := rry
    e phi psi hI.1 hA hAR nT hne hreg hN cW
  obtain ⟨s, F, K, _, g, hFc, hFi, _, hK, _, _, hKs, _,
    abw, hgi, hFg, hgS, _⟩ :=
    naf
      e a09 hI.1 hS hlocal
  obtain ⟨n, T, hcover, hdis, aDX⟩ :=
    ab3U K hK F g hFc hFi hKs
      abw.continuousOn hgi hFg hgS
  refine ⟨n, T, hcover, hdis, ?_⟩
  intro i
  obtain ⟨hcompact, hconn, xO, O, hO, hTO⟩ := aDX i
  have hTS : T i ⊆ S := by rw [← hcover]; exact subset_iUnion T i
  have abp := rrz e hO hTO hlocal
  have hTi (x : T i) : Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(T i, X0)) x) := by
    have heq : (⟨Subtype.val, continuous_subtype_val⟩ : C(T i, X0)) =
        (⟨Subtype.val, continuous_subtype_val⟩ : C(S, X0)).comp
          (ContinuousMap.inclusion hTS) := rfl
    rw [heq, FundamentalGroup.map_comp]
    exact (hinj ((ContinuousMap.inclusion hTS) x)).comp
      (FundamentalGroup.e4S hTS xO x)
  exact ⟨hcompact, hconn, xO,
    ab3Z e psi auY hI hcompact
      (hTS.trans inter_subset_left) aal aam ha hb fO kJ theta
      (hTS.trans inter_subset_right) hconn hTi abp⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.acr
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
theorem rpl
    {X α : Type*} [Qb X] [T2Space X]
    {e : α → Qa X V3} {N : Set X} {j : V2 → X}
    (hN : Qc N) (he : j3 e N)
    (P : uY e N j)
    (hopen : IsOpen ((Subtype.val : N → X) ⁻¹' P.acw))
    (rim : C(Q, frontier N)) (lW : ∀ z : Q, (rim z : X) = j z)
    (anv : FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (dO.acZ.map rim.continuous)) ≠ 1)
    (a8r : arQ e N (frontier N)) :
    ∃ aLy : arQ e P.vY (frontier P.vY),
      aLy.complexity < a8r.complexity := by
  obtain ⟨hcompact, _, cW, _, _, hne⟩ := P.a9y hN hopen
  have j8 := P.efY hN he hopen
  have hcap : P.map (0, (1 / 2 : ℝ)) ∈ P.agy := by
    exact ⟨(0, 1 / 2), ⟨mem_closedBall_self zero_le_one, Or.inr rfl⟩, rfl⟩
  have edD : (frontier P.vY).Nonempty :=
    ⟨_, cW.symm.subset (Or.inr hcap)⟩
  obtain ⟨aLy⟩ := j8.gXZ hcompact
    (hne.mono interior_subset) isClosed_empty isClosed_frontier (by simp)
    (empty_union _).symm edD
  refine ⟨aLy, ?_⟩
  have aa9 : P.wR ⊆ N := by
    rintro _ ⟨z, hz, rfl⟩
    exact P.inside ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  apply P.kpB
    (U := univ) (univ_inter (frontier N)) (mapsTo_univ _ _)
    (P.f5G he.closed (by norm_num : (1 / 2 : ℝ) ≤ 1) hopen)
    cW he hN (union_subset he.closed.frontier_subset aa9)
    j8.closed.frontier_subset rim lW anv a8r aLy
end PoincareMT.aY.acr
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.acr
local notation "V3" => (Fin 3 → ℝ)
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "B" => agD (Fin 1) (Fin 2) L
local notation "p" => (4 * (128 : ℝ))
local notation "C" => AddCircle p
local notation "Q" => aKy
local notation "E" => aoO (Fin 1) (Fin 2) L
private instance : Fact (0 < p) := ⟨by norm_num⟩
theorem abXC
    {α β : Type*} (e : α → Qa X V3)
    (d : β → Qa X V3)
    (hd : aex (Fin 1) (Fin 2) L d)
    (phi : C(H, H))
    (jw : aa8 e d (acD (Fin 1) (Fin 2) L phi))
    (hI : alo e R)
    (F0 : (ContinuousMap.id H).HomotopyRel phi B)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < p)
    (he : j3 e (wQ phi a b))
    (he' : j3 e (wQ phi b (a + p)))
    (cW : frontier (wQ phi a b) = (wQ phi a b ∩ frontier R) ∪
      (v7 phi (a : C) ∪ v7 phi (b : C)))
    (arA : frontier (wQ phi b (a + p)) =
      (wQ phi b (a + p) ∩ frontier R) ∪
        (v7 phi (a : C) ∪ v7 phi (b : C)))
    (hinj : ∀ theta ∈ ({a, b} : Set ℝ), ∀ x : v7 phi (theta : C),
      Function.Injective (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(v7 phi (theta : C), X)) x))
    (aCa : ∀ uv ∈ ({(a, b), (b, a + p)} : Set (ℝ × ℝ)),
      ∀ theta ∈ ({uv.1, uv.2} : Set ℝ),
        ∀ x ∈ v7 phi (theta : C) ∩ frontier R,
          ∃ (ell lambda : V3 →ᴬ[ℝ] ℝ) (w z : V3) (G : Qa X V3),
            ell.contLinear w = 1 ∧ ell.contLinear z = 0 ∧ lambda.contLinear z = 1 ∧
            x ∈ G.source ∧ ell (G x) = 0 ∧
            (∀ i, (e i).symm.trans G ∈ jz V3) ∧
            (∀ y ∈ G.source, y ∈ wQ phi uv.1 uv.2 ↔ 0 ≤ ell (G y)) ∧
            (∀ y ∈ G.source, y ∈ wQ phi uv.1 uv.2 ∩ frontier R ↔
              ell (G y) = 0 ∧ 0 ≤ lambda (G y)) ∧
            ∀ y ∈ G.source, y ∈ v7 phi (theta : C) ↔
              ell (G y) = 0 ∧ lambda (G y) ≤ 0)
    {theta : ℝ} (lX : theta ∈ ({a, b} : Set ℝ))
    {S : Set X} (hSne : S.Nonempty) (hS : S ⊆ v7 phi (theta : C))
    (xO : ∀ x ∈ S, connectedComponentIn (v7 phi (theta : C)) x = S)
    (lW : Disjoint S (frontier R)) :
    ∃ (psi : C(H, H)) (K : Set X) (T : phi.HomotopyRel psi B),
      Qc K ∧ K ⊆ interior R ∧ S ⊆ interior K ∧
      aa8 e d (acD (Fin 1) (Fin 2) L psi) ∧
      Nonempty ((ContinuousMap.id H).HomotopyRel psi B) ∧
      (∀ (t : unitInterval) (x : H), ((E).symm x : X) ∉ interior K → T (t, x) = phi x) ∧
      (∀ (t : unitInterval) (x : H), (Q (T (t, x))).1 = (Q (phi x)).1) ∧
      psi ⁻¹' B = phi ⁻¹' B ∧ Disjoint S (v7 psi (theta : C)) ∧
      (∀ s ∈ ({a, b} : Set ℝ),
        v7 psi (s : C) = v7 phi (s : C) \ K ∧
        ∀ x : v7 psi (s : C), Function.Injective (FundamentalGroup.map
          (⟨Subtype.val, continuous_subtype_val⟩ : C(v7 psi (s : C), X)) x)) ∧
      j3 e (wQ psi a b) ∧
      frontier (wQ psi a b) = (wQ psi a b ∩ frontier R) ∪
        (v7 psi (a : C) ∪ v7 psi (b : C)) ∧
      j3 e (wQ psi b (a + p)) ∧
      frontier (wQ psi b (a + p)) = (wQ psi b (a + p) ∩ frontier R) ∪
        (v7 psi (a : C) ∪ v7 psi (b : C)) ∧
      ∀ uv ∈ ({(a, b), (b, a + p)} : Set (ℝ × ℝ)),
        ∀ s ∈ ({uv.1, uv.2} : Set ℝ),
          ∀ x ∈ v7 psi (s : C) ∩ frontier R,
            ∃ (ell lambda : V3 →ᴬ[ℝ] ℝ) (w z : V3) (G : Qa X V3),
              ell.contLinear w = 1 ∧ ell.contLinear z = 0 ∧ lambda.contLinear z = 1 ∧
              x ∈ G.source ∧ ell (G x) = 0 ∧
              (∀ i, (e i).symm.trans G ∈ jz V3) ∧
              (∀ y ∈ G.source, y ∈ wQ psi uv.1 uv.2 ↔ 0 ≤ ell (G y)) ∧
              (∀ y ∈ G.source, y ∈ wQ psi uv.1 uv.2 ∩ frontier R ↔
                ell (G y) = 0 ∧ 0 ≤ lambda (G y)) ∧
              ∀ y ∈ G.source, y ∈ v7 psi (s : C) ↔
                ell (G y) = 0 ∧ lambda (G y) ≤ 0 := by
  let : T2Space X := ((Homeomorph.refl (Fin 1 → ℝ)).prodCongr
    (aHc (Fin 2))).isEmbedding.t2Space
  have haI : a ∈ Ico (0 : ℝ) (0 + p) := ⟨ha.le, by linarith⟩
  have hbI : b ∈ Ico (0 : ℝ) (0 + p) := ⟨(ha.trans hab).le, by linarith⟩
  have hdis : Disjoint (v7 phi (a : C)) (v7 phi (b : C)) := by
    rw [bpG, bpG]
    apply disjoint_left.mpr
    intro x hx hy
    exact hab.ne ((AddCircle.coe_eq_coe_iff_of_mem_Ico haI hbI).mp (hx.2.symm.trans hy.2))
  obtain ⟨other, hpair, fx9, gXS⟩ : ∃ other : C,
      (((theta : C) = (a : C) ∧ other = (b : C)) ∨
        ((theta : C) = (b : C) ∧ other = (a : C))) ∧
      frontier (wQ phi a b) = (wQ phi a b ∩ frontier R) ∪
        (v7 phi (theta : C) ∪ v7 phi other) ∧
      Disjoint (v7 phi (theta : C)) (v7 phi other) := by
    rcases lX with rfl | rfl
    · exact ⟨(b : C), Or.inl ⟨rfl, rfl⟩, cW, hdis⟩
    · exact ⟨(a : C), Or.inr ⟨rfl, rfl⟩, by simpa only [union_comm] using cW,
        hdis.symm⟩
  obtain ⟨D, K, SK, _, ⟨ball⟩, _, hK, hKR, _, hSK, _, _, lower, upper,
      jG, horder, j4, dvm, cMX, fq⟩ :=
    abXD e d phi jw hI F0 ha hab hb hpair
      he fx9 gXS (aCa (a, b) (Or.inl rfl) theta lX)
      (hinj theta lX) hSne hS xO lW isOpen_univ (subset_univ S)
  have dvn (s : ℝ) (hs : s ∈ ({a, b} : Set ℝ)) :
      (s : C) ∉ ((↑) : ℝ → C) '' Icc lower upper := by
    rintro ⟨z, hz, hzs⟩
    have hzI : z ∈ Ico (0 : ℝ) (0 + p) :=
      ⟨(jG.trans_le hz.1).le, by linarith [hz.2]⟩
    rcases hs with rfl | rfl
    · exact dvm (((AddCircle.coe_eq_coe_iff_of_mem_Ico hzI haI).mp hzs) ▸ hz)
    · exact cMX (((AddCircle.coe_eq_coe_iff_of_mem_Ico hzI hbI).mp hzs) ▸ hz)
  obtain ⟨psi, T, aad, nT, jU, hB, hrange, aQt⟩ :=
    abXE hd phi jw ball hKR lower upper jG horder j4
      (by intro x hx; rw [← fq]; exact mem_image_of_mem _ hx)
  have gcY (x : H) (hx : ((E).symm x : X) ∉ K) : psi x = phi x :=
    (T.apply_one x).symm.trans (nT 1 x (fun hi => hx (interior_subset hi)))
  have kO (x : R) (hx : (x : X) ∈ K) :
      aZi psi (E x) ≠ (a : C) ∧ aZi psi (E x) ≠ (b : C) := by
    have hr : aZi psi (E x) ∈ ((↑) : ℝ → C) '' Icc lower upper :=
      hrange (E x) (by simpa only [Homeomorph.symm_apply_apply] using hx)
    exact ⟨fun h => dvn a (Or.inl rfl) (h ▸ hr),
      fun h => dvn b (Or.inr rfl) (h ▸ hr)⟩
  have ana (s : ℝ) (hs : s ∈ ({a, b} : Set ℝ)) :
      v7 psi (s : C) = v7 phi (s : C) \ K :=
    aQt (s : C) (dvn s hs)
  have aHS (s : ℝ) (hs : s ∈ ({a, b} : Set ℝ)) :
      Disjoint (v7 phi (s : C)) (frontier K) := by
    apply disjoint_left.mpr
    intro x hx hxK
    rw [ball.frontier_eq] at hxK
    have cVE : aT3 phi x ∈ ((↑) : ℝ → C) '' Icc lower upper := by
      rw [← fq]
      exact mem_image_of_mem _ hxK
    rw [bpG] at hx
    exact dvn s hs (hx.2 ▸ cVE)
  have c5X (s : ℝ) (hs : s ∈ ({a, b} : Set ℝ)) :
      ∀ x : v7 psi (s : C), Function.Injective (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(v7 psi (s : C), X)) x) := by
    rw [ana s hs]
    exact FundamentalGroup.m8L
      hK.isClosed (aHS s hs) (hinj s hs)
  obtain ⟨ejt, eju, abXF, abXG⟩ :=
    abXH phi psi
      (c := 0) ha hab (by simpa only [zero_add] using hb) he he' cW arA
      hK.isClosed hKR gcY kO
  refine ⟨psi, K, T, hK, hKR, hSK, aad, ⟨F0.trans T⟩, nT, jU, hB, ?_,
    (fun s hs => ⟨ana s hs, c5X s hs⟩), ejt, eju, abXF, abXG, ?_⟩
  · rw [ana theta lX]
    exact disjoint_left.mpr fun x hx hy => hy.2 (interior_subset (hSK hx))
  · intro uv huv s hs x hx
    have hxK : x ∉ K := fun h => hx.2.2 (hKR h)
    have ajL : x ∈ v7 phi (s : C) :=
      (kpm phi psi gcY (s : C) x hxK).mp hx.1
    exact roO e phi psi hK.isClosed hKR gcY
      uv.1 uv.2 (s : C) hx.2 (aCa uv huv s hs x ⟨ajL, hx.2⟩)
end PoincareMT.aY.acr
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
open PoincareMT.aY PoincareMT.aY.dO
open Poincare.Topology.Orientation.ProjectivePlane
namespace Geometry.aaU
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
variable {X ι : Type} [Qb X] {e : ι → Qa X V3}
  {S : SimplicialComplex ℝ (V1 × V2)} {g : (V1 × V2) → X}
  {r : X → ℝ} {C R : Set X} {st : Stage e S g r C} {F : Bool → Set X}
open Classical in
set_option maxHeartbeats 1200000 in
theorem bw9.acBq
    (P : bw9 st R F) (O : aqA st.Carrier) :
    letI : Fintype P.model.boundary.faces := (P.model.finite.subset P.model.boundary_le).fintype
    ∃ C₀ : P.model.boundary.lJ.pZ.ConnectedComponent,
      let A := P.model.boundary.abX C₀
      letI : Fintype A.faces :=
        (P.model.finite.subset ((P.model.boundary.aqj C₀).trans
          P.model.boundary_le)).fintype
      let N := A.ai9 P.mark
      let C := A.aaB.auK N
      A.aiu = 0 ∧ (∀ b, P.aia b ≤ A) ∧
      C.faces.Finite ∧
      (∀ s ∈ C.faces, ∃ t ∈ C.faces, t.card = 3 ∧ s ⊆ t) ∧
      (∀ v ∈ C.vertices, IsConnected (C.link v).space) ∧
      IsPreconnected (C.space ∪ ⋃ b,
        (P.model.boundary.ai9 (P.aia b)).space) ∧
      ∃ (c : ∀ b : Bool, m9 1 (1 / 8) ≃ₜ
          (P.model.boundary.ai9 (P.aia b)).space)
        (B : Bool × Bool → SimplicialComplex ℝ (P.model.sample → ℝ × V3))
        (gamma : ∀ i, Q2 ≃ₜ (B i).space),
        (∀ b, (c b).f8) ∧
        (∀ b x, (c b x : P.model.sample → ℝ × V3) ∈ (P.aia b).space ↔ depth 1 x = 0) ∧
        (∀ b x, (c b x : P.model.sample → ℝ × V3) ∈ C.space ↔
          depth 1 x = -(1 / 8 : ℝ) ∨ depth 1 x = 1 / 8) ∧
        (∀ i, B i ≤ C) ∧ (∀ i, (gamma i).f8) ∧
        Pairwise (fun i j ↦ Disjoint (B i).space (B j).space) ∧
        (∀ s, s ∈ (N ⊓ C).faces ↔ ∃ i, s ∈ (B i).faces) ∧
        (∀ s ∈ C.faces, s.card = 2 →
          {t | t ∈ C.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard =
            if ∃ i, s ∈ (B i).faces then 1 else 2) ∧
        (∀ i, (B i).space ⊆
          (P.model.boundary.ai9 (P.aia i.1)).space) ∧
        ∀ i x, (c i.1 x : P.model.sample → ℝ × V3) ∈ (B i).space ↔
          depth 1 x = if i.2 then (1 / 8 : ℝ) else -(1 / 8 : ℝ) := by
  classical
  let : Fintype P.model.boundary.faces := (P.model.finite.subset P.model.boundary_le).fintype
  obtain ⟨C₀, hzero, lW, hC, hpure, abz, k9, hconn, c, hc, lP, j8⟩ :=
    P.acBn O
  let A := P.model.boundary.abX C₀
  let : Fintype A.faces :=
    (P.model.finite.subset ((P.model.boundary.aqj C₀).trans
      P.model.boundary_le)).fintype
  let N := A.ai9 P.mark
  let C := A.aaB.auK N
  have hmark : P.mark ≤ A := by
    intro s hs
    change s ∈ P.mark.faces at hs
    rw [P.cV3] at hs
    exact hs.elim (fun hs ↦ lW false hs) (fun hs ↦ lW true hs)
  have hN : N = P.model.boundary.ai9 P.mark :=
    P.model.boundary.fvA C₀ P.mark hmark
  have fq : (N ⊓ C).space =
      ((P.model.boundary.ai9 (P.aia false)).space ∪
        (P.model.boundary.ai9 (P.aia true)).space) ∩ C.space := by
    rw [A.q48 P.mark]
    change N.space ∩ C.space = _
    rw [hN, (P.model.boundary.ai9 P.mark).ki8
      _ _ P.i23]
  have hfinite : (N ⊓ C).faces.Finite := hC.subset (fun _ hs ↦ hs.2)
  obtain ⟨B, gamma, hBK, kN, hdis, q7, hBN, oW⟩ :=
    Annuli.q49 (N ⊓ C) hfinite
      (fun b ↦ (P.model.boundary.ai9 (P.aia b)).space) C.space
      P.gZy fq c hc j8
  refine ⟨C₀, hzero, lW, hC, hpure, abz, hconn, c, B, gamma,
    hc, lP, j8, ?_, kN, hdis, q7, ?_, hBN, oW⟩
  · intro i s hs
    exact (hBK i hs).2
  · intro s hs hsc
    have hm : s ∈ N.faces ↔ ∃ i, s ∈ (B i).faces := by
      rw [← q7]
      exact ⟨fun h ↦ ⟨h, hs⟩, fun h ↦ h.1⟩
    rw [k9 s hs hsc, hm]
    split_ifs <;> rfl
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
open PoincareMT.aY PoincareMT.aY.dO
open Poincare.Topology.Orientation.ProjectivePlane
namespace Geometry.aaU
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
variable {X ι : Type} [Qb X] {e : ι → Qa X V3}
  {S : SimplicialComplex ℝ (V1 × V2)} {g : (V1 × V2) → X}
  {r : X → ℝ} {C R : Set X} {st : Stage e S g r C} {F : Bool → Set X}
open Classical in
theorem bw9.acBm
    (P : bw9 st R F)
    (C₀ : P.model.boundary.lJ.pZ.ConnectedComponent)
    (lW : ∀ b, P.aia b ≤ P.model.boundary.abX C₀) :
    letI : Fintype P.model.boundary.faces := (P.model.finite.subset P.model.boundary_le).fintype
    let A := P.model.boundary.abX C₀
    letI : Fintype A.faces :=
      (P.model.finite.subset ((P.model.boundary.aqj C₀).trans
        P.model.boundary_le)).fintype
    let N := A.ai9 P.mark
    let C := A.aaB.auK N
    ∀ (c : ∀ b : Bool, m9 1 (1 / 8) ≃ₜ
          (P.model.boundary.ai9 (P.aia b)).space)
      (_ : ∀ b, (c b).f8)
      (B : Bool × Bool → SimplicialComplex ℝ (P.model.sample → ℝ × V3))
      (gamma : ∀ i, sphere (0 : V2) 1 ≃ₜ (B i).space)
      (_ : ∀ i, (gamma i).f8)
      (_ : Pairwise (fun i j ↦ Disjoint (B i).space (B j).space))
      (_ : ∀ s, s ∈ (N ⊓ C).faces ↔ ∃ i, s ∈ (B i).faces),
      C.aiu = A.aiu := by
  classical
  let : Fintype P.model.boundary.faces := (P.model.finite.subset P.model.boundary_le).fintype
  let A := P.model.boundary.abX C₀
  let : Fintype A.faces :=
    (P.model.finite.subset ((P.model.boundary.aqj C₀).trans
      P.model.boundary_le)).fintype
  let N := A.ai9 P.mark
  dsimp only
  intro c hc B gamma kN avM q7
  have hmark : P.mark ≤ A := by
    intro s hs
    change s ∈ P.mark.faces at hs
    rw [P.cV3] at hs
    exact hs.elim (fun hs ↦ lW false hs) (fun hs ↦ lW true hs)
  have hN : N = P.model.boundary.ai9 P.mark :=
    P.model.boundary.fvA C₀ P.mark hmark
  have hunion : N.faces = ⋃ b : Bool,
      (P.model.boundary.ai9 (P.aia b)).faces := by
    rw [hN, P.i23]
    ext s
    simp only [mem_union, mem_iUnion, Bool.exists_bool]
  obtain ⟨hpure, _, _⟩ := P.i24
  have hdim : ∀ s ∈ A.faces, s.card ≤ 3 := by
    intro s hs
    obtain ⟨t, _, hst, htc⟩ := hpure s hs.1
    exact (Finset.card_le_card hst).trans_eq htc
  have hB : (N ⊓ A.aaB.auK N).faces =
      ⋃ i, (B i).faces := by
    ext s
    rw [q7]
    exact mem_iUnion.symm
  exact Annuli.q45 A hdim N
    (A.bJ4 P.mark)
    (fun b ↦ P.model.boundary.ai9 (P.aia b)) hunion
    P.gZy c hc B hB avM gamma kN
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology wZ
open PoincareMT.aY PoincareMT.aY.dO
namespace Geometry.aaU
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Ann" => m9 8 1
local notation "Circle" => AddCircle (4 * (8 : ℝ))
variable {U M ι : Type*} [Qd U] [Qg ℝ U]
  [Qb M] {e : ι → Qa M V3}
  {S : SimplicialComplex ℝ U} {f : U → M} {r : M → ℝ} {C : Set M}
theorem bVl.exists_normalized
    {s t : Stage e S f r C} (step : Step s t)
    {R : Set M} {F : Bool → Set M}
    (A : bVl t R F)
    (he : j3 e R) (hF : ∀ b, F b ⊆ frontier R)
    (hopen : ∀ b, IsOpen ((Subtype.val : frontier R → M) ⁻¹' F b))
    (hdis : Disjoint (F false) (F true)) :
    ∃ B : bVl t R F,
      ∀ x y : Ann, x ≠ y →
        (step.projection ∘ step.inclusion) (B.map x) =
          (step.projection ∘ step.inclusion) (B.map y) →
        Nonempty (b3w s.charts (step.projection ∘ step.inclusion)
          B.map Ann (s.projection ⁻¹' R) x y) := by
  obtain ⟨K, acyK, hK, hKb, ⟨D⟩⟩ := A.acyL step he hF hopen
  have aq5 : D.K.space = Ann := D.ayU.trans hK
  obtain ⟨repairs⟩ := D.acxt aq5 hKb he
    (union_subset (hF false) (hF true)) ((hopen false).union (hopen true))
  let g := repairs.composite 1 ∘ D.endpoint
  obtain ⟨abw, hgi, hgR, kZ, _⟩ := repairs.mV7
  have acyM : e5 t.charts g Ann := aq5 ▸ abw
  have rBQ : IsEmbedding (fun x : Ann => g x) :=
    hgi.comp (Homeomorph.setCongr aq5.symm).isEmbedding
  let original : C(Ann, R) :=
    ⟨fun x => ⟨t.projection (g x), hgR (aq5.symm.subset x.property)⟩,
      (t.projection.continuous.comp rBQ.continuous).subtype_mk _⟩
  have apy (b : Bool) : ∃ gamma' : C(Circle, F b),
      (∀ z, (gamma' z : M) = t.projection (g (ab3 b z))) ∧
      ¬ (a2h original b).Nullhomotopic := by
    let u : C(Circle, acyK.space) :=
      ⟨fun z => ⟨ab3 b z, hKb.symm.subset (by
          simp only [mem_ofPred_eq, bcZ]
          cases b <;> simp)⟩,
        (continuous_subtype_val.comp (b3t b)).subtype_mk _⟩
    let gamma : C(Circle, F b) :=
      ⟨fun z => ⟨t.projection (A.map (ab3 b z)), A.mark b z⟩,
        (t.projection.continuous.comp
          (A.embedding.continuous.comp (b3t b))).subtype_mk _⟩
    let projection : C(F b, R) :=
      ⟨fun x => ⟨x, he.closed.frontier_subset (hF b x.property)⟩,
        continuous_subtype_val.subtype_mk _⟩
    have aze : ¬ (projection.comp gamma).Nullhomotopic := by
      have hh : projection.comp gamma = a2h A.original b := by
        apply ContinuousMap.ext
        intro z
        exact Subtype.ext (A.bKi (ab3 b z)).symm
      rw [hh]
      exact A.essential b
    obtain ⟨gamma', _, hvalue, hnon⟩ :=
      repairs.acxs F hF hopen hdis b u gamma
        (fun _ => rfl) projection aze
    refine ⟨gamma', hvalue, ?_⟩
    have hh : projection.comp gamma' = a2h original b := by
      apply ContinuousMap.ext
      intro z
      exact Subtype.ext (hvalue z)
    rwa [hh] at hnon
  let B : bVl t R F := {
    map := g
    original := original
    bKi := fun _ => rfl
    afd := acyM
    embedding := rBQ
    proper := fun x => (kZ x (aq5.symm.subset x.property)).trans
      (by rw [hKb]; rfl)
    mark := fun b z => by
      obtain ⟨gamma', hvalue, _⟩ := apy b
      rw [← hvalue z]
      exact (gamma' z).property
    essential := fun b => (apy b).choose_spec.2 }
  refine ⟨B, ?_⟩
  intro x y hne hxy
  have hh := repairs.mV8
    ⟨x, aq5.symm.subset x.property⟩ ⟨y, aq5.symm.subset y.property⟩
    (fun h => hne (Subtype.ext (congrArg (fun z : D.K.space => (z : P2)) h))) hxy
  simpa only [aq5] using hh
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ Topology
open _root_.dO
namespace PoincareMT.aY.dO.Annuli
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Q" => sphere (0 : V2) 1
local notation "Cyl" => Set.prod Q (Icc (-1 : ℝ) 1)
local notation "Circle" => AddCircle (4 * (8 : ℝ))
local notation "Ann" => m9 8 1
theorem acyw
    {X ι : Type*} [Qb X] [T2Space X]
    (e : ι → Qa X V3)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    {R : Set X}
    (f₀ : P2 → X) (hf₀ : e5 e f₀ Ann)
    (hfR : MapsTo f₀ Ann R)
    (aBq : ∀ x ∈ Ann, f₀ x ∈ frontier R ↔ depth 8 x = -1 ∨ depth 8 x = 1)
    (M : Annuli.asJ f₀ Ann)
    (hinterior : MapsTo f₀ (aac f₀ Ann) (interior R))
    (mD : ∀ x ∈ Ann, ∀ y ∈ Ann, x ≠ y → f₀ x = f₀ y →
      Nonempty (Annuli.arZ e f₀ Ann R x y))
    {l d : ℝ} (hd : 0 < d) (oT : 4 * d < l)
    (A : Fin 2 → Set P2) (B : ∀ k, azb l d (A k)) (j : Fin 2)
    (hA : ∀ k, A k ⊆ {p : P2 | -1 < depth 8 p ∧ depth 8 p < 1})
    (aZe : aeD 8 1 ⊆ (B j.rev).outer.inside)
    (aF5 : closure (B j.rev).outer.inside ⊆ (B j).inner.inside)
    (i : Fin 2 → M.Index)
    (agG : ∀ k, (fun p : m9 l d ↦ ((B k).chart p : P2)) ''
      {p | depth l p = 0} = M.pieces (i k))
    (htrace : ∀ k x, x ∈ A k → x ∈ aac f₀ Ann → x ∈ M.pieces (i k))
    (τ : (P2 × ℝ) → X) (hτ : e5 e τ (aeU l d))
    (hτR : MapsTo τ (aeU l d) (interior R))
    (abD : ∀ z ∈ aeU l d, ∀ w ∈ aeU l d,
      τ z = τ w ↔ z.1 = w.1 ∧
        (z.2 : Qf (4 * l)) = (w.2 : Qf (4 * l)))
    (hvalue : ∀ (k : Fin 2) (t : ℝ) (_ht : t ∈ Icc 0 (4 * l)) (u : Icc (-d) d),
      f₀ ((B k).chart ⟨aen l (by linarith) ((t : Qf (4 * l)), u),
        ax1 hd oT _ u⟩) = τ (a05 k u, t))
    (hpre : ∀ x ∈ Ann, f₀ x ∈ τ '' aeU l d ↔ x ∈ A j ∪ A j.rev) :
    ∃ (G : P2 → X) (q : Bool → Circle ≃ₜ Circle),
      e5 e G Ann ∧ MapsTo G Ann R ∧
      (∀ x ∈ Ann, G x ∈ frontier R ↔ depth 8 x = -1 ∨ depth 8 x = 1) ∧
      (∀ b z, G (ab3 b z) = f₀ (ab3 b (q b z))) ∧
      IsLocallyInjective (fun x : Ann ↦ G x) ∧
      Qc (aac G Ann) ∧
      MapsTo G (aac G Ann) (interior R) ∧
      (∀ x ∈ Ann, ∀ y ∈ Ann, x ≠ y → G x = G y →
        Nonempty (Annuli.arZ e G Ann R x y)) ∧
      (∀ x ∈ Ann, ∀ y ∈ Ann, ∀ z ∈ Ann,
        x ≠ y → x ≠ z → G x = G y → G x = G z → y = z) ∧
      Nonempty (Annuli.asJ G Ann) ∧
      Nat.card (ConnectedComponents (aac G Ann)) <
        Nat.card (ConnectedComponents (aac f₀ Ann)) := by
  obtain ⟨D⟩ := Annuli.q5H e B j lV
    hd oT (b := d / 2) (by linarith) (by linarith) (L := 8) (d := 1)
    (by norm_num) (by norm_num) hA aZe aF5 f₀ hf₀ τ hτ abD hvalue hpre
  obtain ⟨H, G, q, hH, hG, hGv, f9g, a15, hcount, kZ⟩ :=
    D.acyx hA aZe
  have ahb : ∀ k (p : m9 l d),
      ((B k).chart p : P2) ∈ aac f₀ Ann → depth l p = 0 := by
    intro k p hp
    obtain ⟨q, hq, heq⟩ := (agG k).symm.subset
      (htrace k ((B k).chart p) ((B k).chart p).property hp)
    exact ((B k).chart.injective (Subtype.ext heq)) ▸ hq
  obtain ⟨c₀, c, U, W, H₁, _, _, _, hci, hcc, _, gUM, duh, iS1, iS2,
    hUK, hWS, hU, hW, _, bNs, _, hnew⟩ :=
      D.q5L H hH hGv hd aF5 ahb
  let iS3 := (aeD 8 (-1) \ (B j).outer.inside) ∪
    (closure (B j.rev).inner.inside \ interior (aeD 8 1))
  have mUg : IsClosed iS3 :=
    (D.iSY.choose_spec.1.isCompact.union D.iSZ.choose_spec.1.isCompact).isClosed
  have iS4 : iS3 ⊆ Ann := union_subset D.e2P D.e2Q
  obtain ⟨K, hK, hKS, _⟩ := hH.choose_spec.1
  have aq5 : Qc Ann := hKS ▸ K.adC hK
  let p : aac f₀ Ann → aac f₀ Ann := fun x ↦
    ⟨M.ae4 ⟨x, M.space.symm.subset x.property⟩,
      M.space.subset (M.ae4 ⟨x, M.space.symm.subset x.property⟩).property⟩
  have hp : Qe p := (continuous_subtype_val.comp
    (M.ae4.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _
  have bGc (x) : f₀ (p x) = f₀ x := M.value ⟨x, M.space.symm.subset x.property⟩
  have c5r (x) : (p x : P2) ≠ x := M.free ⟨x, M.space.symm.subset x.property⟩
  have bFW (x : aac f₀ Ann) (y : P2) (hy : y ∈ Ann)
      (heq : f₀ x = f₀ y) (hne : (x : P2) ≠ y) : y = (p x : P2) :=
    M.unique ⟨x, M.space.symm.subset x.property⟩ y hy hne heq
  have hcompact : Qc (aac f₀ Ann) :=
    M.space ▸ M.graph.adC M.finite
  obtain ⟨hGc, b4Q, e2V, iS5, e8R, clx⟩ :=
    Annuli.iSL iS4 mUg aq5 aq5 hcompact
      p hp bGc c5r bFW hinterior mD c hci hcc duh iS1 iS2
      (hUK.trans iS4) hWS hU hW hf₀.continuousOn hG.continuousOn H₁ bNs hnew
  have eMV : MapsTo G Ann R := by
    intro x hx
    have him := D.image.subset (a15.subset ⟨x, hx, rfl⟩)
    rcases him with (⟨y, hy, heq⟩ | ⟨y, hy, heq⟩) | ⟨y, hy, heq⟩
    · exact heq ▸ hfR (D.e2P hy)
    · obtain ⟨z, hz, hzv⟩ := D.kjo ⟨y, hy, rfl⟩
      rw [← heq, ← hzv]
      exact interior_subset (hτR hz)
    · exact heq ▸ hfR (D.e2Q hy)
  have a4U : Disjoint (τ '' aeU l d) (frontier R) := by
    apply disjoint_left.mpr
    rintro x ⟨z, hz, rfl⟩ hx
    exact disjoint_left.mp disjoint_interior_frontier (hτR hz) hx
  have hnext : Nonempty (Annuli.asJ G Ann) := by
    rw [← hKS]
    exact Annuli.e2T lV K hK
      (by simpa only [hKS] using hG) (by simpa only [hKS] using eMV)
      (by simpa only [hKS] using b4Q) (by simpa only [hKS] using e2V)
      (by simpa only [hKS] using e8R) (by simpa only [hKS] using iS5)
  exact ⟨G, q, hG, eMV, fun x hx ↦ kZ (frontier R) aBq a4U ⟨x, hx⟩,
    f9g, clx, hGc, e2V, e8R, iS5, hnext,
    hcount.trans_lt (D.q5f M i hd aF5 agG htrace)⟩
end PoincareMT.aY.dO.Annuli
end
section
open Set Metric Geometry
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
local notation "J" => Icc (0 : ℝ) 1
theorem acwx
    {X ι E B : Type*} [Qb X] [T2Space X]
    [Qd E] [Qg ℝ E] [FiniteDimensional ℝ E]
    [Qb B] [CompactSpace B] [PreconnectedSpace B]
    {e : ι → Qa X V3} {R A T Z O : Set X}
    (hR : Qc R) (he : j3 e R)
    {j : V2 → X} (hj : e5 e j Disk) (hji : InjOn j Disk)
    (hjR : MapsTo j Disk R) (brJ : ∀ x ∈ Disk, j x ∈ frontier R ↔ x ∈ Rim)
    (hO : IsOpen O) (hjO : j '' Disk ⊆ O)
    {d q W : Set E} {a b : E}
    (hd : c8 P2 d q) (hW : c8 ℝ W {a, b})
    (hWq : W ⊆ q) (hab : a ≠ b)
    {f : E → X} (hf : e5 e f d) (hfi : InjOn f d)
    (hsubset : f '' d ⊆ j '' Disk)
    (hA : IsClosed A) (hT : IsClosed T) (hZ : IsClosed Z)
    (hWA : Disjoint (f '' W) A) (hfZ : Disjoint (f '' d) Z)
    (hfT : ∀ x ∈ d, f x ∈ T ↔ x ∈ W)
    (p : B × J → X) (hp : Qe p) (hpR : ∀ z, p z ∈ R)
    (hp0 : ∀ b, p (b, ⟨0, by norm_num⟩) ∈ j '' Disk)
    (hpzero : ∀ z, p z ∈ j '' Disk ↔ (z.2 : ℝ) = 0)
    (hcover : A ⊆ (j '' Disk) ∪ range p ∪ Z) :
    ∃ k : E → X, e5 e k d ∧ InjOn k d ∧
      MapsTo k d R ∧ MapsTo k d O ∧ EqOn k f W ∧
      Disjoint (k '' d) A ∧ (∀ x ∈ d, k x ∈ T ↔ x ∈ W) ∧
      ∀ x ∈ d, k x ∈ frontier R ↔ f x ∈ frontier R := by
  obtain ⟨u, hu, hui, azI, hvalue⟩ :=
    qSD he.compatible hd hf hfi hj hji hsubset
  let qu : d → Disk := fun x ↦ ⟨u x, azI x.property⟩
  have hqu : Qe qu := hu.continuousOn.domRestrict.subtype_mk _
  let Q : Set Disk := range qu
  let : CompactSpace d := isCompact_iff_compactSpace.mp hd.isCompact
  have hQ : Qc Q := isCompact_range hqu
  have hQZ (z : Disk) (hz : z ∈ Q) : j z ∉ Z := by
    obtain ⟨x, rfl⟩ := hz
    change j (u x) ∉ Z
    rw [hvalue x x.property]
    exact fun hxZ ↦ Set.disjoint_left.mp hfZ ⟨x, x.property, rfl⟩ hxZ
  obtain ⟨P, δ, positive, hPO, hδ, aqE, kO⟩ :=
    mJa hR he hj hji hjR brJ hO hjO
      p hp hpR hp0 hpzero hQ hZ hQZ hcover
  let contact := d ∩ f ⁻¹' A
  have kS : Qc contact := hd.isCompact.of_isClosed_subset
    (hf.continuousOn.preimage_isClosed_of_isClosed hd.isCompact.isClosed hA) inter_subset_left
  have iae : contact ⊆ d \ W := by
    intro x hx
    exact ⟨hx.1, fun hxW ↦ Set.disjoint_left.mp hWA ⟨x, hxW, rfl⟩ hx.2⟩
  obtain ⟨w, K, hw, hK, hKd, hCK, a8M, ar3, ara⟩ :=
    qSE hd hW hWq hab kS iae
      (by norm_num : (0 : ℝ) < 1)
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let g : K × I → X := fun z ↦ P.map (u z.1, (z.2 : ℝ))
  have hg : Qe g := P.polyhedral.continuousOn.comp_continuous
    ((hu.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_fst)
      (fun z ↦ (hKd z.1.property).1)).prodMk
        (continuous_subtype_val.comp continuous_snd))
    (fun z ↦ ⟨azI (hKd z.1.property).1, z.2.property⟩)
  obtain ⟨r, hr, _, aG1⟩ := hg.ciJ hT.isOpen_compl (by
    intro x
    change P.map (u x, 0) ∉ T
    rw [P.central _ (azI (hKd x.property).1), hvalue _ (hKd x.property).1]
    exact fun h ↦ (hKd x.property).2 ((hfT x (hKd x.property).1).mp h))
  let ε := min δ r
  have hε : 0 < ε := lt_min hδ hr
  have hεδ : ε ≤ δ := min_le_left _ _
  have hεr : ε ≤ r := min_le_right _ _
  let v : E → ℝ := fun x ↦ if positive then -(ε * w x) else ε * w x
  have hv : fF v d := by
    cases positive
    · exact (hw.postcomp (ε • ContinuousAffineMap.id ℝ ℝ)).congr (fun _ _ ↦ rfl)
    · exact (hw.postcomp ((-ε) • ContinuousAffineMap.id ℝ ℝ)).congr
        (fun x _ ↦ by simp [v])
  have dAY (x : E) (hx : x ∈ d) : |v x| ≤ ε := by
    have hwx := a8M x hx
    have hmul : 0 ≤ ε * w x := mul_nonneg hε.le hwx.1
    have hle : ε * w x ≤ ε := by nlinarith [hwx.2]
    cases positive <;> simp only [v, Bool.false_eq_true, reduceIte, abs_neg,
      abs_of_nonneg hmul] <;> exact hle
  have hvI (x : E) (hx : x ∈ d) : v x ∈ I := by
    have hh := abs_le.mp (dAY x hx)
    constructor <;> linarith
  have aom (x : E) (hx : x ∈ d \ K) : v x = 0 := by
    simp only [v, ara x hx, mul_zero, neg_zero, ite_self]
  obtain ⟨L, hL, hLd, hLf⟩ := hu
  have r7 : fF (fun x ↦ (u x, v x)) d :=
    (show fF u d from ⟨L, hL, hLd, hLf⟩).prod_mk hv
  let k : E → X := fun x ↦ P.map (u x, v x)
  have hk : e5 e k d := by
    rw [← hLd]
    exact P.polyhedral.afH L hL (hLd.symm ▸ r7)
      (fun x hx ↦ ⟨azI (hLd.subset hx), hvI x (hLd.subset hx)⟩)
  have hki : InjOn k d := by
    intro x hx y hy hxy
    exact hui hx hy (congrArg Prod.fst (P.injective
      ⟨azI hx, hvI x hx⟩ ⟨azI hy, hvI y hy⟩ hxy))
  have aas (x : E) (hx : x ∈ W) : k x = f x := by
    have hxd := hd.1 (hWq hx)
    change P.map (u x, v x) = f x
    rw [aom x ⟨hxd, fun hxK ↦ (hKd hxK).2 hx⟩,
      P.central _ (azI hxd), hvalue x hxd]
  refine ⟨k, hk, hki, fun x hx ↦ P.inside ⟨azI hx, hvI x hx⟩,
    fun x hx ↦ hPO ⟨azI hx, hvI x hx⟩, aas, ?_, ?_, ?_⟩
  · apply Set.disjoint_left.mpr
    rintro y ⟨x, hx, rfl⟩ hy
    by_cases aiL : w x = 0
    · have hvx : v x = 0 := by simp only [v, aiL, mul_zero, neg_zero, ite_self]
      have hfx : f x ∈ A := by
        simpa only [k, hvx, P.central _ (azI hx), hvalue x hx] using hy
      exact (ne_of_gt (ar3 x ⟨hx, hfx⟩)) aiL
    · apply kO ⟨u x, azI hx⟩ ⟨⟨x, hx⟩, rfl⟩ ⟨v x, hvI x hx⟩ _ hy
      have hwp : 0 < w x := lt_of_le_of_ne (a8M x hx).1 (Ne.symm aiL)
      have hm : 0 < ε * w x := mul_pos hε hwp
      have eCe : ε * w x ≤ δ := by nlinarith [(a8M x hx).2]
      cases positive <;> simp only [v, Bool.false_eq_true, reduceIte]
      · exact ⟨hm, eCe⟩
      · exact ⟨by linarith, by linarith⟩
  · intro x hx
    constructor
    · intro hkt
      by_cases hxK : x ∈ K
      · exact (aG1 ⟨x, hxK⟩ ⟨v x, hvI x hx⟩ ((dAY x hx).trans hεr) hkt).elim
      · have hfx : f x ∈ T := by
          simpa only [k, aom x ⟨hx, hxK⟩, P.central _ (azI hx), hvalue x hx] using hkt
        exact (hfT x hx).mp hfx
    · intro hxW
      rw [aas x hxW]
      exact (hfT x hx).mpr hxW
  · intro x hx
    exact (P.proper _ ⟨azI hx, hvI x hx⟩).trans
      ((brJ _ (azI hx)).symm.trans (by rw [hvalue x hx]))
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology wZ
open _root_.dO
namespace PoincareMT.aY.dO.Annuli.aH2
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem acpF
    {X ι : Type*} [MetricSpace X]
    {e : ι → Qa X V3} {R : Set X}
    (hR : Qc R) (he : j3 e R)
    {A₀ A₁ S₀ S₁ : Set P2} {L d : ℝ} (hd : 0 < d) (oT : 4 * d < L)
    (B₀ : azb L d A₀) (B₁ : azb L d A₁)
    (f₀ f₁ : P2 → X) (hS₀ : Qc S₀) (hS₁ : Qc S₁)
    (hf₀ : e5 e f₀ S₀) (hf₁ : e5 e f₁ S₁)
    (bZb : InjOn f₀ S₀) (hf₁i : InjOn f₁ S₁)
    (bjM : closure B₀.outer.inside ⊆ S₀)
    (bKd : closure B₁.outer.inside ⊆ S₁)
    (b3l : MapsTo f₀ (closure B₀.outer.inside) (interior R))
    (b7M : MapsTo f₁ (closure B₁.inner.inside) (interior R))
    (τ : C3 → X) (hτ : e5 e τ (_root_.dO.aeU L d))
    (hτR : MapsTo τ (_root_.dO.aeU L d) (interior R))
    (abD : ∀ z ∈ _root_.dO.aeU L d, ∀ w ∈ _root_.dO.aeU L d,
      τ z = τ w ↔ z.1 = w.1 ∧ (z.2 : Qf (4 * L)) = (w.2 : Qf (4 * L)))
    (gZc : Disjoint (f₁ '' closure B₁.inner.inside) (f₀ '' S₀))
    (hA : ∀ z ∈ _root_.dO.aeU L d, τ z ∈ f₁ '' S₁ ↔ z.1.2 = z.1.1)
    (hB : ∀ z ∈ _root_.dO.aeU L d, τ z ∈ f₀ '' S₀ ↔ z.1.2 = -z.1.1)
    (o9 : ∀ p : m9 L d, depth L p = -d →
      ∀ s ∈ Icc 0 (4 * L), (p : P2) = aen L (by linarith) ((s : Qf (4 * L)), -d) →
        f₀ (B₀.chart p) = τ ((-d, d), s))
    (p8 : ∀ (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d)
      (p : m9 L d), (p : P2) = aen L (by linarith) ((s : Qf (4 * L)), u) →
        f₁ (B₁.chart p) = τ ((u, u), s)) :
    ∃ k : P2 → X, e5 e k (closure B₀.outer.inside) ∧
      InjOn k (closure B₀.outer.inside) ∧ MapsTo k (closure B₀.outer.inside) (interior R) ∧
      EqOn k f₀ (B₀.outer.boundary ℝ) ∧
      Disjoint (k '' closure B₀.outer.inside) (f₁ '' S₁) ∧
      (∀ x ∈ closure B₀.outer.inside, k x ∈ f₀ '' S₀ ↔ x ∈ B₀.outer.boundary ℝ) := by
  classical
  let : Fact (0 < 4 * L) := ⟨by linarith⟩
  have hD₀ := B₀.outer.aK1 B₀.aN9 B₀.aOa
  have hD₁ := B₁.inner.aK1 B₁.aGu B₁.aGv
  have dG4 : closure B₁.inner.inside ⊆ S₁ :=
    B₁.nested.trans (subset_closure.trans bKd)
  obtain ⟨K₀, _, hK₀, rzK, _, _⟩ := hD₀.aN8
  obtain ⟨K₁, _, hK₁, rzL, _, _⟩ := hD₁.aN8
  have hf₀D : e5 e f₀ (closure B₀.outer.inside) :=
    rzK ▸ hf₀.restrict_finite K₀ hK₀ (rzK.subset.trans bjM)
  have hf₁D : e5 e f₁ (closure B₁.inner.inside) :=
    rzL ▸ hf₁.restrict_finite K₁ hK₁ (rzL.subset.trans dG4)
  obtain ⟨v, hv, hve, aas, bFC, b5G, himage⟩ :=
    acpZ e he.compatible hd oT B₀ B₁ f₀ f₁ hf₁D
      (hf₁i.mono dG4) τ hτ abD (image_mono dG4) gZc hA hB o9
      (fun p _ s hs hp => p8 s hs ⟨d, by linarith, le_rfl⟩ p hp)
  have hvi : InjOn v (closure B₀.outer.inside) := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (hve.injective (show
      (fun z : closure B₀.outer.inside => v z) ⟨x,hx⟩ =
      (fun z : closure B₀.outer.inside => v z) ⟨y,hy⟩ from hxy))
  have lW : v '' B₀.outer.boundary ℝ = f₀ '' B₀.outer.boundary ℝ := image_congr aas
  have hinter : (v '' closure B₀.outer.inside) ∩ (f₀ '' closure B₀.outer.inside) =
      v '' B₀.outer.boundary ℝ := by
    rw [lW]
    apply Subset.antisymm
    · exact fun _ hy => b5G.subset ⟨hy.1, image_mono bjM hy.2⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨⟨x,hD₀.1 hx,aas hx⟩,⟨x,hD₀.1 hx,rfl⟩⟩
  obtain ⟨sphere⟩ := mKE he.compatible hD₀ hD₀
    hv hf₀D hvi (bZb.mono bjM) lW hinter
  let S := v '' closure B₀.outer.inside ∪ f₀ '' closure B₀.outer.inside
  have hvR : MapsTo v (closure B₀.outer.inside) (interior R) := by
    intro x hx
    rcases himage.subset ⟨x,hx,rfl⟩ with h | h
    · obtain ⟨y,hy,hyx⟩ := h
      exact hyx ▸ b7M hy
    · obtain ⟨z,hz,hzx⟩ := h
      have hzT : z ∈ _root_.dO.aeU L d :=
        ⟨⟨hz.1.1, by simpa only [mem_singleton_iff.mp hz.1.2] using
          (show       d ∈ Icc (-d) d from ⟨by linarith,le_rfl⟩)⟩,hz.2⟩
      exact hzx ▸ hτR hzT
  have hSR : S ⊆ interior R := union_subset (image_subset_iff.mpr hvR)
    (image_subset_iff.mpr b3l)
  have hCS : v '' closure B₀.outer.inside ⊆ S := subset_union_left
  have neM : S ⊆ v '' closure B₀.outer.inside ∪ f₀ '' S₀ :=
    union_subset_union_right _ (image_mono bjM)
  obtain ⟨p,hp,kZ,hpzero,k56,_⟩ := acp0
    hd oT (show 0 < d / 2 by linarith) (show d / 2 < d by linarith)
    B₁ f₁ (hf₁.continuousOn.mono bKd) (hf₁i.mono bKd) τ
    (A := f₁ '' S₁) (B := f₀ '' S₀)
    (fun x hx => ⟨x,bKd hx,rfl⟩) hB bFC hCS neM p8
  obtain ⟨Z,hZ,acp1,hcover⟩ := acp2
    hd oT (show 0 < d / 2 by linarith) (show d / 2 < d by linarith)
    B₁ f₁ hS₁ hf₁.continuousOn hf₁i bKd τ bFC hCS p8 p k56
  have rzM : Disjoint (v '' B₀.outer.boundary ℝ) (f₁ '' S₁) := by
    apply Set.disjoint_left.mpr
    rintro y ⟨x,hx,rfl⟩ hy
    exact Set.disjoint_left.mp gZc (bFC.subset ⟨⟨x,hD₀.1 hx,rfl⟩,hy⟩)
      ⟨x,bjM (hD₀.1 hx),(aas hx).symm⟩
  have hvB (x : P2) (hx : x ∈ closure B₀.outer.inside) :
      v x ∈ f₀ '' S₀ ↔ x ∈ B₀.outer.boundary ℝ := by
    constructor
    · intro hh
      obtain ⟨y,hy,hyx⟩ := b5G.subset ⟨⟨x,hx,rfl⟩,hh⟩
      have hxy := hvi (hD₀.1 hy) hx ((aas hy).trans hyx)
      exact hxy ▸ hy
    · intro hh
      exact ⟨x,bjM hx,(aas hh).symm⟩
  have hp0 (b : Qf (4 * L)) :
      p (b,⟨0,by norm_num⟩) ∈ v '' (closure B₀.outer.inside \ B₀.outer.boundary ℝ) := by
    have hb : p (b,0) ∈ f₁ '' closure B₁.inner.inside :=
      image_mono hD₁.1 (hpzero.subset ⟨b,rfl⟩)
    have hc := bFC.symm.subset hb
    obtain ⟨x,hx,hxp⟩ := hc.1
    refine ⟨x,⟨hx,?_⟩,hxp⟩
    intro hxr
    exact Set.disjoint_left.mp rzM ⟨x,hxr,hxp⟩ hc.2
  obtain ⟨k,hk,hki,hkR,hkv,hkA,hkB⟩ := acpR
    sphere hR he hSR hD₀ v hv hvi (fun x hx => hCS ⟨x,hx,rfl⟩)
    (hS₁.image_of_continuousOn hf₁.continuousOn).isClosed
    (hS₀.image_of_continuousOn hf₀.continuousOn).isClosed hZ rzM acp1 hvB
    p hp hp0 kZ hcover
  exact ⟨k,hk,hki,hkR,fun x hx => (hkv hx).trans (aas hx),hkA,hkB⟩
end PoincareMT.aY.dO.Annuli.aH2
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY
open aqa
local notation "V3" => (Fin 3 → ℝ)
local notation "X0" => lY (Fin 0) (Fin 3) afV
theorem j3.act8
    {ι : Type*} {e : ι → Qa X0 V3} {R S : Set X0}
    (he : j3 e R) (hR : Qc R) (hS : S ⊆ frontier R) (x : S)
    (xO : _root_.connectedComponentIn (frontier R) (x : X0) = S)
    (hnt : Nontrivial (Qh S x))
    (hinj : Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(S, X0)) x)) :
    IsClopen ((Subtype.val : frontier R → X0) ⁻¹' S) ∧
    ∃ (s : Finset R) (K : SimplicialComplex ℝ (s → ℝ × V3))
      (F : (s → ℝ × V3) → X0) (H : K.space ≃ₜ S)
      (model : aGT 64 K) (h : (Qf (64 : ℝ) × Qf (64 : ℝ)) ≃ₜ S),
      K.faces.Finite ∧ e5 e F K.space ∧
      (∀ z : K.space, F z = (H z : X0)) ∧
      ∀ z : Square 64, h (projection 64 z) = H (model.map z) := by
  rcases x with ⟨x, hxS⟩
  change _root_.connectedComponentIn (frontier R) x = S at xO
  let : T2Space X0 :=
    (afz.trans ahg).isEmbedding.t2Space
  let : Fact (0 < (64 : ℝ)) := ⟨by norm_num⟩
  have hx : x ∈ frontier R := hS hxS
  have ejO : Nontrivial (Qh (_root_.connectedComponentIn (frontier R) (x : X0))
      ⟨x, mem_connectedComponentIn hx⟩) := by
    subst S
    exact hnt
  have hinj' : Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ :
        C(_root_.connectedComponentIn (frontier R) (x : X0), X0)) ⟨x, mem_connectedComponentIn hx⟩) := by
    subst S
    exact hinj
  obtain ⟨s, _, K, F, H, _, _, hK, hF, aos, _, ⟨model⟩⟩ :=
    he.rAC e he.cover he.compatible hR x hx ejO hinj'
  obtain ⟨h, hvalue⟩ := ncd 64 model
  let H' := H.trans (Homeomorph.setCongr xO)
  refine ⟨he.nbT hR hx xO,
    s, K, F, H', model, h.trans H', hK, hF, fun z => (aos z).symm, ?_⟩
  intro z
  change H' (h (projection 64 z)) = H' (model.map z)
  rw [hvalue]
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
theorem rxh
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {R : Set X} {j₀ j₁ : V2 → X}
    (P₀ : uY e R j₀) (P₁ : uY e R j₁)
    (hR : Qc R) (he : j3 e R)
    (aEU : IsOpen ((Subtype.val : R → X) ⁻¹' P₀.acw))
    (hdis : Disjoint (P₀.map '' (Disk ×ˢ I)) (P₁.map '' (Disk ×ˢ I)))
    (bkR : ∀ v : ℝ, 0 < v → v ≤ 1 →
      IsOpen ((Subtype.val : R → X) ⁻¹' (P₁.map '' (Disk ×ˢ Ioo (-v) v)))) :
    ∃ Q₁ : uY e P₀.vY j₁, Q₁.map = P₁.map ∧
      j3 e P₀.vY ∧ Qc P₀.vY ∧
      j3 e Q₁.vY ∧ Qc Q₁.vY ∧
      Disjoint P₀.wR Q₁.wR ∧
      IsOpen ((Subtype.val : P₀.vY → X) ⁻¹' Q₁.acw) ∧
      frontier Q₁.vY = (frontier P₀.vY \ Q₁.acw) ∪ Q₁.agy ∧
      Q₁.wR ∩ Q₁.vY = Q₁.agy ∧
      Q₁.wR ∪ Q₁.vY = P₀.vY ∧
      (interior Q₁.vY).Nonempty := by
  have cKW : P₀.wR ⊆ P₀.map '' (Disk ×ˢ I) := by
    apply image_mono
    intro z hz
    exact ⟨hz.1,by linarith [hz.2.1],by linarith [hz.2.2]⟩
  have rxi : P₀.acw ⊆ P₀.map '' (Disk ×ˢ I) := by
    apply image_mono
    intro z hz
    exact ⟨hz.1,by linarith [hz.2.1],by linarith [hz.2.2]⟩
  have ndC : P₀.agy ⊆ P₀.map '' (Disk ×ˢ I) := by
    rw [← P₀.b7A]
    exact sdiff_subset.trans cKW
  have kO (z : V2 × ℝ) (hz : z ∈ Disk ×ˢ I) :
      P₁.map z ∉ P₀.map '' (Disk ×ˢ I) :=
    fun h => disjoint_left.mp hdis h (mem_image_of_mem P₁.map hz)
  obtain ⟨eHd,afBa,aJg,_,_,_⟩ := P₀.a9y hR aEU
  have he₀ : j3 e P₀.vY := P₀.efY hR he aEU
  let Q₁ : uY e P₀.vY j₁ := {
    map := P₁.map
    polyhedral := P₁.polyhedral
    injective := P₁.injective
    embedding := P₁.embedding
    inside := fun z hz => ⟨P₁.inside hz,fun h => kO z hz (rxi h)⟩
    central := P₁.central
    proper := by
      intro z hz
      rw [aJg]
      constructor
      · rintro (h|h)
        · exact (P₁.proper z hz).mp h.1
        · exact (kO z hz (ndC h)).elim
      · intro h
        exact Or.inl ⟨(P₁.proper z hz).mpr h,fun h => kO z hz (rxi h)⟩ }
  have hinc : Continuous (Set.inclusion (show P₀.vY ⊆ R from sdiff_subset)) :=
    continuous_inclusion _
  have ndD : IsOpen ((Subtype.val : P₀.vY → X) ⁻¹' Q₁.acw) := by
    exact (bkR (1/2) (by norm_num) (by norm_num)).preimage hinc
  obtain ⟨c7t,_,ctT,gYW,a8F,hne₁⟩ := Q₁.a9y eHd ndD
  have he₁ : j3 e Q₁.vY := Q₁.efY eHd he₀ ndD
  refine ⟨Q₁,rfl,he₀,eHd,he₁,c7t,?_,ndD,ctT,gYW,a8F,hne₁⟩
  apply hdis.mono cKW
  apply image_mono
  intro z hz
  exact ⟨hz.1,by linarith [hz.2.1],by linarith [hz.2.2]⟩
end PoincareMT.aY.dO.Annuli
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
local notation "L" => afI (Fin 1)
local notation "X" => lY (Fin 2) (Fin 1) L
local notation "R" => p7 (Fin 2) (Fin 1) L
local notation "H" => abh (Fin 2) (Fin 1) L
local notation "B" => agD (Fin 2) (Fin 1) L
local notation "p" => (4 * (128 : ℝ))
theorem acaz
    {α β : Type*} {e : α → Qa X V3}
    {d : β → Qa X V3}
    (he : j3 e R) (hd : aex (Fin 2) (Fin 1) L d)
    (phi : C(H, H))
    (jw : aa8 e d (acD (Fin 2) (Fin 1) L phi))
    (F : (ContinuousMap.id H).HomotopyRel phi B)
    (j : V2 → X) (hj : e5 e j D)
    (hemb : Topology.IsEmbedding (fun z : D => j z)) (hDR : MapsTo j D R)
    (kZ : ∀ z : D, j z ∈ frontier R ↔ (z : V2) ∈ Q)
    (lW : ∀ z ∈ Q, j z = dKc L z)
    {U : Set X} (hU : IsOpen U) (hDU : j '' D ⊆ U) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 / 2 ∧ ∃ P : uY e R j,
      MapsTo P.map (D ×ˢ I) U ∧
      (∀ z ∈ Q, ∀ t ∈ I, P.map (z, t) = aFE (z, a * t)) ∧
      (∀ v : ℝ, 0 < v → v ≤ 1 →
        IsOpen ((Subtype.val : R → X) ⁻¹' (P.map '' (D ×ˢ Ioo (-v) v))) ∧
        IsOpen ((Subtype.val : frontier R → X) ⁻¹' (P.map '' (Q ×ˢ Ioo (-v) v)))) ∧
      e5 e aFE
        (Q ×ˢ Icc (a / 2) (p - a / 2)) ∧
      InjOn aFE (Q ×ˢ Icc (a / 2) (p - a / 2)) ∧
      aFE '' (Q ×ˢ Icc (a / 2) (p - a / 2)) =
        frontier R \ P.acw ∧
      (∀ z ∈ Q, P.map (z, (1 / 2 : ℝ)) =
        aFE (z, a / 2)) ∧
      (∀ z ∈ Q, P.map (z, -(1 / 2 : ℝ)) =
        aFE (z, p - a / 2)) ∧
      ∃ h : (Q ×ˢ Icc (a / 2) (p - a / 2) : Set (V2 × ℝ)) ≃ₜ
          (frontier R \ P.acw : Set X),
        ∀ z, (h z : X) = aFE z := by
  obtain ⟨a, ha, a8q, P, hPU, hmark, hopen⟩ :=
    ach6 he hd phi jw F j hj hemb hDR kZ lW hU hDU
  have hapos : 0 < a / 2 := by linarith
  have happ : a / 2 < p / 2 := by norm_num at a8q ⊢; linarith
  have himage := P.rwl ha a8q hmark
  obtain ⟨aeB, aec⟩ := P.rwk hmark
  obtain ⟨h, hval⟩ := ach7 hapos happ
  have htarget := (nc7 hapos happ).symm.trans himage
  refine ⟨a, ha, a8q, P, hPU, hmark, hopen,
    rwG hd phi jw F hapos happ,
    ndn hapos, himage, aeB, aec,
    h.trans (Homeomorph.setCongr htarget), ?_⟩
  exact hval
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY
namespace aqa
noncomputable def aGT.transport
    {E F : Type*} [Qd E] [Qg ℝ E] [FiniteDimensional ℝ E]
    [Qd F] [Qg ℝ F]
    {p : ℝ} [Fact (0 < p)] {K : SimplicialComplex ℝ E} {J : SimplicialComplex ℝ F}
    (M : aGT p K) (H : K.space ≃ₜ J.space) (hH : H.f8) :
    aGT p J := by
  refine {
    map := (⟨H, H.continuous⟩ : C(K.space, J.space)).comp M.map
    surjective := H.surjective.comp M.surjective
    fibers := ?_
    d0s := ?_ }
  · intro z w
    exact H.injective.eq_iff.trans (M.fibers z w)
  · obtain ⟨f, hf, hvalue⟩ := hH
    obtain ⟨u, hu, dZw⟩ := M.d0s
    have hmap : MapsTo u (aMN p) K.space := by
      intro z hz
      let w : Square p := (⟨z.1, hz.1⟩, ⟨z.2, hz.2⟩)
      rw [show u z = (M.map w : E) from dZw w]
      exact (M.map w).property
    refine ⟨f ∘ u, hf.comp hu hmap, ?_⟩
    intro z
    exact (congrArg f (dZw z)).trans (hvalue (M.map z)).symm
end aqa
local notation "V3" => (Fin 3 → ℝ)
local notation "X0" => lY (Fin 0) (Fin 3) afV
theorem j3.acGb
    {E ι : Type*} [Qd E] [Qg ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X0 V3} {D : Set X0}
    (he : j3 e D) (hD : Qc D) (x : X0) (hx : x ∈ frontier D)
    (hnt : Nontrivial (Qh (_root_.connectedComponentIn (frontier D) x)
      ⟨x, mem_connectedComponentIn hx⟩))
    (hinj : Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ :
        C(_root_.connectedComponentIn (frontier D) x, X0)) ⟨x, mem_connectedComponentIn hx⟩))
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (f : E → X0) (hf : e5 e f K.space)
    (H : K.space ≃ₜ _root_.connectedComponentIn (frontier D) x)
    (hH : ∀ z : K.space, f z = (H z : X0)) :
    Nonempty (aqa.aGT 64 K) := by
  classical
  let : Fact (0 < (64 : ℝ)) := ⟨by norm_num⟩
  obtain ⟨s, coords, J, g, G, _, acGc, _, _, hG, yQ, ⟨M⟩⟩ :=
    he.rAC e he.cover he.compatible hD x hx hnt hinj
  let T : K.space ≃ₜ J.space := H.trans G.symm
  have hT : T.f8 := by
    refine ⟨coords ∘ f, hf.aQN K hK acGc, ?_⟩
    intro z
    change (G.symm (H z) : s → ℝ × V3) = coords (f z)
    calc
      (G.symm (H z) : s → ℝ × V3) = coords (g (G.symm (H z))) :=
        (yQ _ (G.symm (H z)).property).symm
      _ = coords (H z) := by rw [← hG, G.apply_symm_apply]
      _ = coords (f z) := congrArg coords (hH z).symm
  exact ⟨M.transport T.symm hT.symm⟩
end PoincareMT.aY
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT
open Poincare.Geometry.Riemannian.akh
theorem a4J.iKi
    {C : l5.{u}} (S : a4J C)
    [SimplyConnectedSpace C.carrier] :
    Nonempty (Diffeomorph (𝓡 3) (𝓡 3) C.carrier aBi ∞) := by
  letI : CompactSpace C.carrier := isCompact_univ_iff.mp S.compact
  letI : ConnectedSpace C.carrier := connectedSpace_iff_univ.mpr S.connected
  obtain ⟨c, hc, aeV⟩ := S.round
  let g₁ := ac3 S.metric c hc
  let D₁ := asA S.metric S.connection c hc
  have hsec : ∀ (x : C.carrier) (u v : TangentSpace (𝓡 3) x),
      g₁.inner x u u * g₁.inner x v v - (g₁.inner x u v) ^ 2 ≠ 0 →
        g₁.abj.oH x u v = 1 := by
    intro x u v acN
    have e81 : S.metric.inner x u u * S.metric.inner x v v -
        (S.metric.inner x u v) ^ 2 ≠ 0 := by
      intro hz
      apply acN
      change (c * S.metric.inner x u u) * (c * S.metric.inner x v v) -
        (c * S.metric.inner x u v) ^ 2 = 0
      rw [show (c * S.metric.inner x u u) * (c * S.metric.inner x v v) -
          (c * S.metric.inner x u v) ^ 2 =
          c ^ 2 * (S.metric.inner x u u * S.metric.inner x v v -
            (S.metric.inner x u v) ^ 2) by ring, hz, mul_zero]
    have hconst := S.connection.cOk x c
      (fun a b => aeV x a b) u v e81
    have heq : g₁.abj.oH x u v =
        D₁.oH x u v := by
      simp only [aO.oH,
        g₁.abj.eO5 D₁]
      rfl
    rw [heq, cN6, hconst]
    field_simp
  obtain ⟨q, hq, bTD, cg2, _⟩ :=
    g7E g₁ hsec
  letI : PreconnectedSpace (ajl 3) :=
    isPreconnected_iff_preconnectedSpace.mp
      (isConnected_sphere
        (Module.one_lt_rank_of_one_lt_finrank (by simp))
        (0 : EuclideanSpace ℝ (Fin 4)) (by norm_num)).isPreconnected
  letI : Nonempty (ajl 3) :=
    ⟨⟨EuclideanSpace.single (0 : Fin 4) (1 : ℝ), by simp⟩⟩
  letI : LocallyPathConnectedSpace C.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) C.carrier
  have hbij : Function.Bijective q :=
    Poincare.Topology.d2q
      (isLocalHomeomorph_iff_isCoveringMap.mp cg2.isLocalHomeomorph)
  exact ⟨(cg2.diffeomorphOfBijective ⟨hbij.1, hbij.2⟩).symm⟩
end PoincareMT
end
