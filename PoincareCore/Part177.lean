/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Order.Interval.Set.Infinite
import PoincareCore.Part173
import PoincareCore.Part174
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => NormedAddCommGroup
local notation:max "Qc" => NormedSpace
local notation:max "Qd" => TopologicalSpace
local notation:max "Qe" => IsCompact
local notation:max "Qf" => Continuous
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
theorem qy7
    (f f' : S2 -> E3) (v : E3) (c : Real)
    (e d : Qa E2 S2)
    (aMX : closedBall 0 1 ⊆ e.source)
    (dWt : d '' closedBall 0 1 = (e '' ball 0 1)ᶜ)
    (g : E2 -> E3)
    (hcap : ∀ x ∈ closedBall 0 1, f' (d x) = g x)
    (hoff : ∀ p ∈ e '' closedBall 0 1, f' p = f p)
    (kO : ∀ x ∈ closedBall 0 1, inner Real v (g x) ≠ c) :
    (fun p => inner Real v (f' p)) ⁻¹' {c} =
      ((fun p => inner Real v (f p)) ⁻¹' {c}) ∩ e '' ball 0 1 ∧
    ∀ p, inner Real v (f' p) = c ->
      (fun q => inner Real v (f' q)) =ᶠ[𝓝 p] (fun q => inner Real v (f q)) := by
  have ana (p : S2) (hp : inner Real v (f' p) = c) : p ∈ e '' ball 0 1 := by
    by_contra hnot
    have hmem : p ∈ d '' closedBall 0 1 := by rw [dWt]; exact hnot
    obtain ⟨x, hx, hxp⟩ := hmem
    apply kO x hx
    rw [← hcap x hx, hxp, hp]
  have heq : (fun p => inner Real v (f' p)) ⁻¹' {c} =
      ((fun p => inner Real v (f p)) ⁻¹' {c}) ∩ e '' ball 0 1 := by
    ext p
    constructor
    · intro hp
      have he := ana p hp
      refine ⟨?_, he⟩
      change inner Real v (f p) = c
      rw [← hoff p (image_mono ball_subset_closedBall he)]
      exact hp
    · rintro ⟨hp, he⟩
      change inner Real v (f' p) = c
      rw [hoff p (image_mono ball_subset_closedBall he)]
      exact hp
  refine ⟨heq, ?_⟩
  intro p hp
  filter_upwards [(e.isOpen_image_of_subset_source isOpen_ball
    (ball_subset_closedBall.trans aMX)).mem_nhds (ana p hp)] with q hq
  rw [hoff q (image_mono ball_subset_closedBall hq)]
theorem j8x
    (f f' : S2 -> E3) (v : E3) (c : Real)
    (e d : Qa E2 S2)
    (aMX : closedBall 0 1 ⊆ e.source)
    (dWt : d '' closedBall 0 1 = (e '' ball 0 1)ᶜ)
    (g : E2 -> E3)
    (hcap : ∀ x ∈ closedBall 0 1, f' (d x) = g x)
    (hoff : ∀ p ∈ e '' closedBall 0 1, f' p = f p)
    (kO : ∀ x ∈ closedBall 0 1, inner Real v (g x) ≠ c)
    (l7 : ∀ p, inner Real v (f p) = c ->
      mfderiv (𝓡 2) 𝓘(Real, Real) (fun q => inner Real v (f q)) p ≠ 0) :
    ∀ p, inner Real v (f' p) = c ->
      mfderiv (𝓡 2) 𝓘(Real, Real) (fun q => inner Real v (f' q)) p ≠ 0 := by
  obtain ⟨oW, hlocal⟩ := qy7
    f f' v c e d aMX dWt g hcap hoff kO
  intro p hp
  rw [(hlocal p hp).mfderiv_eq]
  exact l7 p (by
    have hmem : p ∈ (fun q => inner Real v (f' q)) ⁻¹' {c} := hp
    rw [oW] at hmem
    exact hmem.1)
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.akl.Terminal
open ahp
private abbrev E2 := EuclideanSpace Real (Fin 2)
theorem zzY
    {t a ρ : Real} (ht : 0 < t) (hρ : 0 ≤ ρ) :
    agC ρ ⊆
      ((fun z : Real × Real => bcQ t (WithLp.toLp 2 ![z.1, z.2])) ''
        (Icc (-a) a ×ˢ Icc 0 1)) ↔ ρ ≤ a ∧ ρ ≤ Real.sqrt t := by
  constructor
  · intro hsub
    have hx : (WithLp.toLp 2 ![0, ρ] : E2) ∈ agC ρ := by
      simpa [agC, abs_of_nonneg hρ] using hρ
    obtain ⟨⟨s, u⟩, ⟨hs, hu⟩, heq⟩ := hsub hx
    have hsr : s = ρ := congrArg (fun x : E2 => x 1) heq
    have hρa : ρ ≤ a := hsr ▸ hs.2
    have hy : (WithLp.toLp 2 ![ρ, 0] : E2) ∈ agC ρ := by
      simpa [agC, abs_of_nonneg hρ] using hρ
    obtain ⟨⟨v, q⟩, ⟨hv, hq⟩, heq'⟩ := hsub hy
    have hv0 : v = 0 := congrArg (fun x : E2 => x 1) heq'
    have hvalue : (2 * q - 1) * Real.sqrt t = ρ := by
      have h := congrArg (fun x : E2 => x 0) heq'
      simpa [bcQ, b7o, b2L, hv0] using h
    have xg : |2 * q - 1| ≤ 1 := by
      apply abs_le.mpr
      constructor <;> linarith [hq.1, hq.2]
    have hbound := mul_le_mul_of_nonneg_right xg (Real.sqrt_nonneg t)
    have mqN : ρ ≤ Real.sqrt t := by
      calc
        ρ = |(2 * q - 1) * Real.sqrt t| := by rw [hvalue, abs_of_nonneg hρ]
        _ = |2 * q - 1| * Real.sqrt t := by
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg t)]
        _ ≤ Real.sqrt t := by simpa using hbound
    exact ⟨hρa, mqN⟩
  · rintro ⟨hρa, mqN⟩ x hx
    have hx0 : |x 0| ≤ ρ := hx.1
    have hx1 : |x 1| ≤ a := hx.2.trans hρa
    let d := Real.sqrt (t + (x 1)^2)
    have hd : 0 < d := Real.sqrt_pos.mpr (by positivity)
    have hroot : Real.sqrt t ≤ d := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (x 1)])
    have hratio : |x 0 / d| ≤ 1 := by
      rw [abs_div, abs_of_pos hd]
      exact (div_le_one hd).mpr (hx0.trans (mqN.trans hroot))
    have hq : (x 0 / d + 1) / 2 ∈ Icc (0 : Real) 1 := by
      have h := abs_le.mp hratio
      constructor <;> linarith [h.1, h.2]
    refine ⟨(x 1, (x 0 / d + 1) / 2), ⟨abs_le.mp hx1, hq⟩, ?_⟩
    ext i
    fin_cases i
    · change (2 * ((x 0 / d + 1) / 2) - 1) * d = x 0
      field_simp
      ring
    · rfl
theorem zzZ
    (A B : Fin 2 → Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞)
    (hA : Disjoint (A 0 '' closedBall 0 1) (A 1 '' closedBall 0 1))
    (hB : Disjoint (B 0 '' closedBall 0 1) (B 1 '' closedBall 0 1))
    {r t w a ρ : Real} (hr : 0 < r) (ht : 0 < t) (htr : t < r ^ 2)
    (hw : 0 < w) (hwr : w ≤ aFW r t)
    (ha : 0 < a) (haw : a < w) (hρ : 0 < ρ)
    (hρa : ρ ≤ a) (hρt : ρ ≤ Real.sqrt t)
    (hstart : ∀ s ∈ Ioo (-w) w, aUW t 1 s ∈
      (A 0 '' sphere (0 : E2) 1) ∩ (B 0 '' sphere (0 : E2) 1))
    (ax8 : ∀ s ∈ Ioo (-w) w, aUW t 0 s ∈
      (A 1 '' sphere (0 : E2) 1) ∩ (B 1 '' sphere (0 : E2) 1))
    (eYn : ∀ x ∈ aiU r,
      x ∈ frontier (A 0 '' closedBall 0 1) ∪ frontier (A 1 '' closedBall 0 1) →
      -(x 0)^2 + (x 1)^2 = -t)
    (d2z : ∀ x ∈ aiU r,
      x ∈ frontier (B 0 '' closedBall 0 1) ∪ frontier (B 1 '' closedBall 0 1) →
      -(x 0)^2 + (x 1)^2 = -t) :
    ρ < r ∧ ∃ K : Set E2, Qe K ∧
      Disjoint K ((fun z : Real × Real =>
        bcQ t (WithLp.toLp 2 ![z.1, z.2])) ''
          (Icc (-a) a ×ˢ Icc 0 1)) ∧
      Disjoint K (agC ρ) ∧
      ∃ Φ : Real → Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞,
        (∀ x, Φ 0 x = x) ∧
        ContDiff Real ∞ (fun z : Real × E2 => Φ z.1 z.2) ∧
        ContDiff Real ∞ (fun z : Real × E2 => (Φ z.1).symm z.2) ∧
        (∀ u x, x ∉ K → Φ u x = x) ∧
        (∀ i, Φ 1 '' (A i '' closedBall 0 1) = B i '' closedBall 0 1) ∧
        ∃ U : Set E2, IsOpen U ∧
          ((fun z : Real × Real => bcQ t (WithLp.toLp 2 ![z.1, z.2])) ''
            (Icc (-a) a ×ˢ Icc 0 1)) ⊆ U ∧
          agC ρ ⊆ U ∧ ∀ u, EqOn (Φ u) id U := by
  have kO (s : Real) (hs : s ∈ Ioo (-w) w) :
      Disjoint ((fun u : Real => iHf ht
        (WithLp.toLp 2 ![s, u])) '' Ioo 0 1)
        ((frontier (A 0 '' closedBall 0 1) ∪ frontier (A 1 '' closedBall 0 1)) ∪
          (frontier (B 0 '' closedBall 0 1) ∪ frontier (B 1 '' closedBall 0 1))) := by
    apply disjoint_left.mpr
    rintro x ⟨u, hu, rfl⟩ hx
    have hs' : s ∈ Ioo (-aFW r t) (aFW r t) :=
      ⟨(neg_le_neg hwr).trans_lt hs.1, hs.2.trans_le hwr⟩
    have hsq := qpK hr ht htr
      (z := WithLp.toLp 2 ![s, u]) (by simpa using hs')
      (by simpa using Ioo_subset_Icc_self hu)
    have ju := qpL ht
      (z := WithLp.toLp 2 ![s, u]) (by simpa using hu)
    have heq : -(bcQ t (WithLp.toLp 2 ![s, u]) 0)^2 +
        (bcQ t (WithLp.toLp 2 ![s, u]) 1)^2 = -t := by
      rcases hx with hx | hx
      · exact eYn _ hsq hx
      · exact d2z _ hsq hx
    exact (ne_of_gt ju) heq
  have u6 (i : Fin 2) (s : Real) (hs : s ∈ Ioo (-w) w) :
      iHf ht (WithLp.toLp 2 ![s, (i : Real)]) ∈
        (A i '' sphere (0 : E2) 1) ∩ (B i '' sphere (0 : E2) 1) := by
    fin_cases i
    · simpa using hstart s hs
    · simpa using ax8 s hs
  obtain ⟨K, hK, hKP, Φ, hΦ0, hΦs, hΦi, bJO, f28, U, hU, hPU, hΦU⟩ :=
    zz0
      A B hA hB (iHf ht) hw ha haw u6 kO
  have qqj := (zzY ht hρ.le).mpr ⟨hρa, hρt⟩
  have hρr : ρ < r := hρa.trans_lt (haw.trans_le hwr |>.trans (gNW hr ht htr))
  exact ⟨hρr, K, hK, hKP, hKP.mono_right qqj, Φ, hΦ0, hΦs, hΦi, bJO,
    f28, U, hU, hPU, qqj.trans hPU, hΦU⟩
end Poincare.Manifold.kG.akl.Terminal
end
end
section
set_option maxHeartbeats 800000
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
private noncomputable def kcM : C3 ≃ᴬ[ℝ] V3 :=
  let L : C3 ≃ₗ[ℝ] V3 :=
    { toFun := fun z => ![z.2, z.1.1, z.1.2]
      invFun := fun x => ((x 1, x 2), x 0)
      left_inv := fun _ => rfl
      right_inv := by intro x; funext i; fin_cases i <;> rfl
      map_add' := by intro x y; funext i; fin_cases i <;> rfl
      map_smul' := by intro r x; funext i; fin_cases i <;> rfl }
  L.toContinuousLinearEquiv.toContinuousAffineEquiv
theorem oG.aarY
    {X ι : Type*} [Qd X] [T2Space X]
    {e : ι → Qa X V3} {S : Set X}
    (s : oG e S) (Q : Qa X V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    {x : X} (hx : x ∈ S) (hxQ : x ∈ Q.source) :
    ∃ B : Qa X V3,
      x ∈ B.source ∧ B.source ⊆ Q.source ∧ B x = 0 ∧
      (∀ i, (e i).symm.trans B ∈ jz V3) ∧
      ∀ y ∈ B.source, y ∈ S ↔ (B y) 0 = 0 := by
  classical
  obtain ⟨J, hJ, _, hxJ, hJQ⟩ :=
    Q.open_target.bYC (Q.map_source hxQ)
  obtain ⟨P, hP, hPs, hPc, hmem⟩ :=
    s.dHM Q hQ J hJ hJQ
  have hxP : Q x ∈ P.space := (hmem _ (interior_subset hxJ)).mp
    (by simpa only [Q.left_inv hxQ] using hx)
  obtain ⟨d, q, hd, hdP, hxd, hopen⟩ :=
    s.f56 Q hQ J P hJ hJQ hP hPs hxP hxJ
  obtain ⟨b, hb, hbq⟩ :=
    (arl : c8 V2
      (closedBall (0 : V2) 1) (sphere (0 : V2) 1)).buh hd
  have fcF : IsClosed q := by
    have heq : q = (fun z : closedBall (0 : V2) 1 => (b z : V3)) ''
        ((Subtype.val : closedBall (0 : V2) 1 → V2) ⁻¹' sphere (0 : V2) 1) := by
      ext z
      constructor
      · intro hz
        let t := b.symm ⟨z, hd.1 hz⟩
        refine ⟨t, ?_, congrArg Subtype.val (b.apply_symm_apply _)⟩
        exact (hbq t).mpr (by simpa only [t, b.apply_symm_apply] using hz)
      · rintro ⟨t, ht, rfl⟩
        exact (hbq t).mp ht
    rw [heq]
    exact (IsCompact.image
      (isClosed_sphere.preimage continuous_subtype_val).isCompact
      (continuous_subtype_val.comp b.continuous)).isClosed
  have aEo : interior q = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    have bLk : interior P.space = ∅ :=
      P.kcN hP (by simpa using hPc)
    have hzP := interior_mono (hd.1.trans hdP) hz
    simp only [bLk, mem_empty_iff_false] at hzP
  have cW : frontier qᶜ = q := by
    rw [frontier_compl, frontier, fcF.closure_eq, aEo, sdiff_empty]
  obtain ⟨H, hxH, _, _, hH, hHi, hHx, hHd⟩ :=
    afP.qOi (by simp) b hb
      (R := qᶜ) (fun t => by rw [cW]; exact (hbq t).symm)
      hxd.1 (by rw [fcF.isOpen_compl.interior_eq]; exact hxd.2)
  obtain ⟨U, hU, hUeq⟩ := isOpen_induced_iff.mp hopen
  have hxU : Q x ∈ U := (Set.ext_iff.mp hUeq ⟨Q x, hxP⟩).mpr hxd
  have hUd (z : V3) (hzP : z ∈ P.space) (hzU : z ∈ U) : z ∈ d :=
    ((Set.ext_iff.mp hUeq ⟨z, hzP⟩).mp hzU).1
  let T := H.trans kcM.toHomeomorph.toOpenPartialHomeomorph
  have hT : T ∈ jz V3 := by
    constructor
    · exact (adV
        kcM.toContinuousAffineMap isOpen_univ).comp hH
    · exact hHi.comp
        (adV
          kcM.symm.toContinuousAffineMap isOpen_univ)
  let V := U ∩ interior J.space
  let D := T.restrOpen V (hU.inter isOpen_interior)
  have hD : D ∈ jz V3 :=
    ⟨hT.1.mono D.open_source inter_subset_left,
      hT.2.mono D.open_target inter_subset_left⟩
  let B := Q.trans D
  refine ⟨B, ⟨hxQ, ⟨hxH, mem_univ _⟩, hxU, hxJ⟩,
    fun _ hy => hy.1, ?_, ?_, ?_⟩
  · change kcM (H (Q x)) = 0
    rw [hHx]
    funext i
    fin_cases i <;> rfl
  · intro i
    simpa only [B, OpenPartialHomeomorph.trans_assoc] using
      (jz V3).trans (hQ i) hD
  · intro y hy
    have hyJ : Q y ∈ J.space := interior_subset hy.2.2.2
    have hyPd : Q y ∈ P.space ↔ Q y ∈ d :=
      ⟨fun h => hUd _ h hy.2.2.1, fun h => hdP h⟩
    have hyS : y ∈ S ↔ Q y ∈ P.space := by
      simpa only [Q.left_inv hy.1] using hmem (Q y) hyJ
    exact hyS.trans (hyPd.trans (hHd (Q y) hy.2.1.1))
theorem oG.gQH
    {X ι : Type*} [Qd X] [T2Space X]
    {e : ι → Qa X V3} {S : Set X}
    (s : oG e S)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (hcover : ∀ x ∈ S, ∃ i, x ∈ (e i).source) {x : X} (hx : x ∈ S) :
    ∃ B : Qa X V3, x ∈ B.source ∧ B x = 0 ∧
      (∀ i, (e i).symm.trans B ∈ jz V3) ∧
      ∀ y ∈ B.source, y ∈ S ↔ (B y) 0 = 0 := by
  obtain ⟨i, hi⟩ := hcover x hx
  obtain ⟨B, hxB, _, hBx, hB, hBS⟩ :=
    s.aarY (e i) (fun j => lV j i) hx hi
  exact ⟨B, hxB, hBx, hB, hBS⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
local notation "V3" => (Fin 3 → ℝ)
theorem iPk
    (K : SimplicialComplex ℝ V3) (hK : K.faces.Finite) {C : Set V3}
    (hC : Qe C) (hcv : Convex ℝ C) (hne : (interior C).Nonempty)
    (hKC : K.space = C) {p q : V3} (hp : p ∈ frontier C)
    (hq : q ∈ frontier C) (hpq : p ≠ q) :
    PoincareMT.aY.j3
      (fun _ : Unit => (Homeomorph.refl V3).toOpenPartialHomeomorph) C := by
  let J := K.aVZ C
  have hJ : J.faces.Finite := K.a8i C hK
  have hJS : J.space = frontier C :=
    K.a8j hC.isClosed hcv hne hKC
  have amm (x : frontier C) : ∃ d r : Set V3,
      c8 (ℝ × ℝ) d r ∧ d ⊆ frontier C ∧ (x : V3) ∈ d \ r ∧
        IsOpen ((Subtype.val : frontier C → V3) ⁻¹' (d \ r)) := by
    have bdt : ∃ y : frontier C, (y : V3) ≠ (x : V3) := by
      by_cases hpx : p = (x : V3)
      · exact ⟨⟨q, hq⟩, fun h => hpq (hpx.trans h.symm)⟩
      · exact ⟨⟨p, hp⟩, hpx⟩
    obtain ⟨y, hy⟩ := bdt
    obtain ⟨d, r, hd, hds, hxd, _, hopen⟩ :=
      J.egh hJ hC hcv hne hJS
        (F := ℝ × ℝ) (by simp [Module.finrank_prod]) y isCompact_singleton
        (singleton_subset_iff.mpr x.property) (by simpa only [mem_singleton_iff] using hy)
    exact ⟨d, r, hd, hds, hxd (mem_singleton _), hopen⟩
  have hreg : closure (interior C) = C := by
    rw [hcv.closure_interior_eq_closure_of_nonempty_interior hne, hC.isClosed.closure_eq]
  apply PoincareMT.aY.afP.rlq
    hC.isClosed hreg J hJ hJS
  rw [hJS]
  exact amm
end Geometry.SimplicialComplex
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
theorem q7D {E : Type*}
    [Qb E] [Qc ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 3)
    {Q : Set V2} {S V : Set E} {f : V2 → E} {z : V2}
    (hf : fF f Q) (hinj : InjOn f Q)
    (hzQ : z ∈ interior Q) (hV : IsOpen V) (hfzV : f z ∈ V)
    (kL : S ∩ V = (f '' Q) ∩ V) :
    ∃ H : Qa E ((ℝ × ℝ) × ℝ),
      f z ∈ H.source ∧ H.source ⊆ V ∧
      H.target = interior (alF.box 1) ∧
      k7 H H.source ∧
      k7 H.symm H.target ∧ H (f z) = 0 ∧
      ∀ x ∈ H.source, x ∈ S ↔ (H x).2 = 0 := by
  let a : V2 ≃ᴬ[ℝ] (ℝ × ℝ) :=
    (ContinuousAffineEquiv.constVAdd ℝ V2 (-z)).trans
      (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).toContinuousAffineEquiv
  have haz : a z = 0 := by
    change (ContinuousLinearEquiv.finTwoArrow ℝ ℝ) (-z + z) = 0
    rw [neg_add_cancel, map_zero]
  have m9A : a.symm 0 = z := by rw [← haz, a.symm_apply_apply]
  let τ : E ≃ᴬ[ℝ] E := ContinuousAffineEquiv.constVAdd ℝ E (-f z)
  have hτz : τ (f z) = 0 := by change -f z + f z = 0; exact neg_add_cancel _
  let Q' := a '' Q
  let g : (ℝ × ℝ) → E := τ ∘ (f ∘ a.symm)
  have hg : fF g Q' :=
    (hf.b72 a.symm).postcomp τ.toContinuousAffineMap
  have hginj : InjOn g Q' := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    have hxy' : τ (f x) = τ (f y) := by
      simpa only [g, Function.comp_apply, a.symm_apply_apply] using hxy
    exact congrArg a (hinj hx hy (τ.injective hxy'))
  have hg0 : g 0 = 0 := by
    change τ (f (a.symm 0)) = 0
    rw [m9A, hτz]
  have h0Q : (0 : ℝ × ℝ) ∈ interior Q' := by
    change (0 : ℝ × ℝ) ∈ interior (a.toHomeomorph '' Q)
    rw [← a.toHomeomorph.image_interior]
    exact ⟨z, hzQ, haz⟩
  have ax9 : g '' Q' = τ '' (f '' Q) := by
    ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      refine ⟨f y, mem_image_of_mem f hy, ?_⟩
      change τ (f y) = τ (f (a.symm (a y)))
      rw [a.symm_apply_apply]
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      refine ⟨a y, mem_image_of_mem a hy, ?_⟩
      change τ (f (a.symm (a y))) = τ (f y)
      rw [a.symm_apply_apply]
  have b4q : (τ '' S) ∩ (τ '' V) = (g '' Q') ∩ (τ '' V) := by
    rw [ax9, ← Set.image_inter τ.injective, ← Set.image_inter τ.injective, kL]
  obtain ⟨C, h0C, hCV, hCt, hC, hCi, hC0, hCS⟩ :=
    ab1n hdim hg hginj hg0 h0Q
      (τ.toHomeomorph.isOpenMap V hV) ⟨f z, hfzV, hτz⟩ b4q
  let H := τ.toHomeomorph.toOpenPartialHomeomorph.trans C
  have hHt : H.target = C.target := by
    change C.target ∩ C.symm ⁻¹' (univ : Set E) = C.target
    rw [preimage_univ, inter_univ]
  have hH : k7 H H.source :=
    hC.comp (adV τ.toContinuousAffineMap isOpen_univ)
  have hHi : k7 H.symm H.target :=
    (adV τ.symm.toContinuousAffineMap isOpen_univ).comp hCi
  have hpH : f z ∈ H.source := by
    change f z ∈ (univ : Set E) ∧ τ (f z) ∈ C.source
    exact ⟨mem_univ _, by rw [hτz]; exact h0C⟩
  refine ⟨H, hpH, ?_, hHt.trans hCt, hH, hHi, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, hyx⟩ := hCV hx.2
    exact τ.injective hyx ▸ hy
  · change C (τ (f z)) = 0
    rw [hτz, hC0]
  · intro x hx
    have hmem : τ x ∈ τ '' S ↔ x ∈ S :=
      ⟨fun ⟨y, hy, hyx⟩ => τ.injective hyx ▸ hy, fun hy => mem_image_of_mem τ hy⟩
    exact hmem.symm.trans (hCS (τ x) hx.2)
end PoincareMT.aY.afP
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set wZ
namespace PoincareMT.aY.dO
local notation "Circle" => AddCircle (4 * (8 : ℝ))
local notation "Ann" => m9 8 1
noncomputable def axd : (unitInterval × Circle) ≃ₜ Ann :=
  (Homeomorph.prodComm unitInterval Circle).trans
    (((Homeomorph.refl Circle).prodCongr
      (iccHomeoI (-1 : ℝ) 1 (by norm_num)).symm).trans
      (cEp (by norm_num : (0 : ℝ) < 8)
        (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : 4 * (1 : ℝ) < 8)).choose)
theorem cWT (x : unitInterval × Circle) :
    axd x = bYZ x := by
  apply Subtype.ext
  have h := (cEp (by norm_num : (0 : ℝ) < 8)
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : 4 * (1 : ℝ) < 8)).choose_spec
  change ((cEp (by norm_num : (0 : ℝ) < 8)
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : 4 * (1 : ℝ) < 8)).choose
      (x.2, (iccHomeoI (-1 : ℝ) 1 (by norm_num)).symm x.1) : ℝ × ℝ) = _
  rw [h, iccHomeoI_symm_apply_coe]
  change aen 8 (by norm_num) (x.2, (1 - -1) * (x.1 : ℝ) + -1) =
    aen 8 (by norm_num) (x.2, 2 * (x.1 : ℝ) - 1)
  congr 2
  ring
@[simp] theorem dtM (z : Circle) :
    axd (0, z) = ab3 false z := by
  rw [cWT, gUA]
@[simp] theorem dJ6 (z : Circle) :
    axd (1, z) = ab3 true z := by
  rw [cWT, gUB]
def bpH : Set Ann := range (ab3 false) ∪ range (ab3 true)
theorem roG (x : unitInterval × Circle) :
    axd x ∈ bpH ↔ x.1 = 0 ∨ x.1 = 1 := by
  constructor
  · rintro (⟨z, hz⟩ | ⟨z, hz⟩)
    · rw [← dtM] at hz
      exact Or.inl (congrArg Prod.fst (axd.injective hz)).symm
    · rw [← dJ6] at hz
      exact Or.inr (congrArg Prod.fst (axd.injective hz)).symm
  · rintro (hx | hx)
    · left
      exact ⟨x.2, by rw [← dtM, ← hx]⟩
    · right
      exact ⟨x.2, by rw [← dJ6, ← hx]⟩
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
namespace PoincareMT.aY.dO
local notation "Circle" => AddCircle (4 * (8 : ℝ))
local notation "Ann" => m9 8 1
local notation "I" => unitInterval
private theorem abXh :
    ∃ T : Ann ≃ₜ Ann, T.f8 ∧ ∀ (t : I) (z : Circle),
      T (bYZ (t, z)) =
        bYZ (t, z + ((32 * (t : ℝ) : ℝ) : Circle)) := by
  obtain ⟨T, hT, _, oA⟩ := q4z
    (L := 8) (d := 1) (a₀ := 0) (a₁ := 32)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨T, hT, ?_⟩
  intro t z
  let : Fact (0 < 4 * (8 : ℝ)) := ⟨by norm_num⟩
  let s : ℝ := AddCircle.equivIco (4 * (8 : ℝ)) 0 z
  have hs : s ∈ Icc 0 (4 * (8 : ℝ)) :=
    ⟨(AddCircle.equivIco _ _ z).property.1,
      by simpa using (AddCircle.equivIco (4 * (8 : ℝ)) 0 z).property.2.le⟩
  have hz : (s : Circle) = z := AddCircle.coe_equivIco
  let u : Icc (-1 : ℝ) 1 :=
    ⟨2 * (t : ℝ) - 1, by constructor <;> linarith [t.property.1, t.property.2]⟩
  have h := oA s hs u
  apply Subtype.ext
  change (T ⟨aen 8 (by norm_num) (z, (u : ℝ)), _⟩ : ℝ × ℝ) = _
  rw [← hz, h]
  change aen 8 (by norm_num)
      (((s + (0 + 32) / 2 + (32 - 0) / (2 * 1) * (u : ℝ) : ℝ) : Circle), u) =
    aen 8 (by norm_num) ((s : Circle) + ((32 * (t : ℝ) : ℝ) : Circle), u)
  rw [← AddCircle.coe_add]
  have heq : s + (0 + 32) / 2 + (32 - 0) / (2 * 1) * (u : ℝ) =
      s + 32 * (t : ℝ) := by dsimp [u]; ring
  rw [heq]
theorem iZN (n : ℤ) :
    ∃ T : Ann ≃ₜ Ann, T.f8 ∧
      (∀ (t : I) (z : Circle), T (bYZ (t, z)) =
        bYZ (t, z + ((32 * (n : ℝ) * (t : ℝ) : ℝ) : Circle))) ∧
      ∀ side z, T (ab3 side z) = ab3 side z := by
  obtain ⟨P, hP, aeB⟩ := abXh
  have aec (t : I) (z : Circle) : P.symm (bYZ (t, z)) =
      bYZ (t, z - ((32 * (t : ℝ) : ℝ) : Circle)) := by
    apply P.injective
    rw [P.apply_symm_apply, aeB, sub_add_cancel]
  have m8J (n : ℤ) : ∃ T : Ann ≃ₜ Ann, T.f8 ∧
      ∀ (t : I) (z : Circle), T (bYZ (t, z)) =
        bYZ (t, z + ((32 * (n : ℝ) * (t : ℝ) : ℝ) : Circle)) := by
    induction n using Int.induction_on with
    | zero =>
      refine ⟨P.trans P.symm, hP.trans hP.symm, ?_⟩
      intro t z
      simp
    | succ n ih =>
      obtain ⟨T, hT, hTv⟩ := ih
      refine ⟨T.trans P, hT.trans hP, ?_⟩
      intro t z
      change P (T _) = _
      rw [hTv, aeB]
      apply congrArg (fun w : Circle => bYZ (t, w))
      rw [add_assoc, ← AddCircle.coe_add]
      apply congrArg (fun r : ℝ => z + (r : Circle))
      push_cast
      ring
    | pred n ih =>
      obtain ⟨T, hT, hTv⟩ := ih
      refine ⟨T.trans P.symm, hT.trans hP.symm, ?_⟩
      intro t z
      change P.symm (T _) = _
      rw [hTv, aec, sub_eq_add_neg, add_assoc, ← AddCircle.coe_neg,
        ← AddCircle.coe_add]
      apply congrArg (fun w : Circle => bYZ (t, w))
      apply congrArg (fun r : ℝ => z + (r : Circle))
      push_cast
      ring
  obtain ⟨T, hT, hTv⟩ := m8J n
  refine ⟨T, hT, hTv, ?_⟩
  intro side z
  cases side
  · simpa using hTv 0 z
  · have hn : ((32 * (n : ℝ) : ℝ) : Circle) = 0 := by
      apply (AddCircle.coe_eq_zero_iff (4 * (8 : ℝ))).mpr
      exact ⟨n, by simp [zsmul_eq_mul]; ring⟩
    simpa [hn] using hTv 1 z
end PoincareMT.aY.dO
end
section
open Set Metric Geometry
namespace PoincareMT.aY.acr
local notation "V2" => (Fin 2 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
local notation "C32" => AddCircle (4 * (8 : ℝ))
private theorem rpD {a b : ℝ} (hab : a < b) :
    ∃ K : SimplicialComplex ℝ ℝ, K.faces.Finite ∧ K.space = Icc a b := by
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ :=
    aa2 hab
  exact ⟨K, hK, hKs⟩
theorem abZR
    {X V ι : Type*} [Qd X]
    [Qb V] [Qc ℝ V] [FiniteDimensional ℝ V]
    (e : ι → Qa X V)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V)
    (f : C32 → X)
    (p8 : e5 e
      (fun t : ℝ => f ((32 * t : ℝ) : C32)) (Icc (0 : ℝ) 1)) :
    ∃ (j : C32 ≃ₜ Q2) (q : V2 → X), e5 e q Q2 ∧
      ∀ z, q (j z) = f z := by
  classical
  let : Fact (0 < (4 * (8 : ℝ))) := ⟨by norm_num⟩
  obtain ⟨j, _, _, _, hu⟩ := dO.mLd
  let u : ℝ → V2 := fun t => j ((32 * t : ℝ) : C32)
  let q : V2 → X := fun x => if hx : x ∈ Q2 then f (j.symm ⟨x, hx⟩) else f 0
  have hq (z : C32) : q (j z) = f z := by
    simp only [q, dif_pos (j z).property, j.symm_apply_apply]
  let I (b : Bool) : Set ℝ := if b then Icc (1 / 2) 1 else Icc 0 (1 / 2)
  have hI (b : Bool) : I b ⊆ Icc (0 : ℝ) 1 := by
    cases b <;> simp only [I, Bool.false_eq_true, if_false, if_true]
    · intro t ht
      exact ⟨ht.1, by linarith [ht.2]⟩
    · intro t ht
      exact ⟨by linarith [ht.1], ht.2⟩
  have hfinite (b : Bool) :
      ∃ K : SimplicialComplex ℝ ℝ, K.faces.Finite ∧ K.space = I b := by
    cases b
    · exact rpD (by norm_num : (0 : ℝ) < 1 / 2)
    · exact rpD (by norm_num : (1 / 2 : ℝ) < 1)
  have hinj (b : Bool) : InjOn u (I b) := by
    intro s hs t ht h
    have dh2 := hI b hs
    have biM := hI b ht
    have hcoe : ((32 * s : ℝ) : C32) = ((32 * t : ℝ) : C32) :=
      j.injective (Subtype.ext h)
    have hs32 : 32 * s ∈ Icc (0 : ℝ) (4 * 8) :=
      ⟨by linarith [dh2.1], by linarith [dh2.2]⟩
    have m9f : 32 * t ∈ Icc (0 : ℝ) (4 * 8) :=
      ⟨by linarith [biM.1], by linarith [biM.2]⟩
    rcases (AddCircle.coR hs32 m9f).mp hcoe with
      hst | ⟨hs0, ht1⟩ | ⟨hs1, ht0⟩
    · linarith
    · cases b <;> simp only [I, Bool.false_eq_true, if_false, if_true] at hs ht
      · linarith [ht.2]
      · linarith [hs.1]
    · cases b <;> simp only [I, Bool.false_eq_true, if_false, if_true] at hs ht
      · linarith [hs.2]
      · linarith [ht.1]
  have aiE (b : Bool) : ∃ K : SimplicialComplex ℝ V2,
      K.faces.Finite ∧ K.space = u '' I b ∧ e5 e q K.space := by
    obtain ⟨J, hJ, hJs⟩ := hfinite b
    have hsub : J.space ⊆ Icc (0 : ℝ) 1 := hJs.subset.trans (hI b)
    have hcomp : e5 e (q ∘ u) J.space :=
      (p8.restrict_finite J hJ hsub).congr (fun t _ => (hq _).symm)
    have aqP := hcomp.rpE
      (hu.restrict J hJ hsub) ((hinj b).mono hJs.subset)
    simpa only [hJs] using aqP
  obtain ⟨K, hK, hKs, hqK⟩ := aiE false
  obtain ⟨L, hL, hLs, hqL⟩ := aiE true
  have muK : I false ∪ I true = Icc (0 : ℝ) 1 := by
    apply Subset.antisymm (union_subset (hI false) (hI true))
    intro t ht
    by_cases h : t ≤ 1 / 2
    · exact Or.inl ⟨ht.1, h⟩
    · exact Or.inr ⟨(lt_of_not_ge h).le, ht.2⟩
  have himage : u '' Icc (0 : ℝ) 1 = Q2 := by
    apply Subset.antisymm
    · rintro x ⟨t, _, rfl⟩
      exact (j _).property
    · intro x hx
      obtain ⟨s, hs, hsz⟩ := AddCircle.eq_coe_Ico (j.symm ⟨x, hx⟩)
      refine ⟨s / 32, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
      have hmul : 32 * (s / 32) = s := by ring
      dsimp only [u]
      rw [hmul, hsz, j.apply_symm_apply]
  have oL : K.space ∪ L.space = Q2 := by
    rw [hKs, hLs, ← image_union, muK, himage]
  exact ⟨j, q, oL ▸ hqK.cL6 lV K L hK hL hqL, hq⟩
end PoincareMT.aY.acr
end
section
open Set Geometry wZ
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "Ann" => m9 8 1
local notation "Circle" => AddCircle (4 * (8 : ℝ))
theorem rBu :
    ∃ H : Ann ≃ₜ Ann, H.f8 ∧ Function.Involutive H ∧
      (∀ x : Ann, depth 8 (H x : P2) = -depth 8 (x : P2)) ∧
      ∀ (b : Bool) (z : Circle), H (ab3 b z) = ab3 (!b) z := by
  obtain ⟨H, hH, ahb, p8⟩ :=
    _root_.dO.gUj (L := 8) (d := 1)
      (by norm_num) (by norm_num)
  have hinv : Function.Involutive H := by
    intro x
    obtain ⟨s, hs, hsp⟩ := a4R (L := 8) (d := 1)
      (by norm_num) (by norm_num) x
    let u : Icc (-1 : ℝ) 1 := ⟨depth 8 (x : P2), arO.mp x.property⟩
    let v : Icc (-1 : ℝ) 1 := ⟨-(u : ℝ), by
      constructor <;> linarith [u.property.1, u.property.2]⟩
    have hpoint : (⟨aen 8 (by norm_num) ((s : Circle), u),
        _root_.dO.ax1 (by norm_num) (by norm_num) _ u⟩ : Ann) = x :=
      Subtype.ext                        hsp.symm
    have hHx : H x = ⟨aen 8 (by norm_num) ((s : Circle), v),
        _root_.dO.ax1 (by norm_num) (by norm_num) _ v⟩ := by
      apply Subtype.ext
      rw [← hpoint]
      exact p8 s hs u
    apply Subtype.ext
    rw [hHx]
    have hh := p8 s hs v
    change (H _) = aen 8 (by norm_num) ((s : Circle), -(-(u : ℝ))) at hh
    rw [neg_neg] at hh
    exact hh.trans hsp.symm
  refine ⟨H, hH, hinv, ahb, ?_⟩
  intro b z
  let : Fact (0 < 4 * (8 : ℝ)) := ⟨by norm_num⟩
  let t := AddCircle.equivIco (4 * (8 : ℝ)) 0 z
  have ht : (t : ℝ) ∈ Icc 0 (4 * (8 : ℝ)) := by
    exact ⟨t.property.1, by simpa only [zero_add] using t.property.2.le⟩
  have htz : ((t : ℝ) : Circle) = z := AddCircle.coe_equivIco
  have hh := p8 t ht ⟨if b then 1 else -1, by cases b <;> norm_num⟩
  rw [htz] at hh
  apply Subtype.ext
  cases b <;> simpa [ab3] using hh
end PoincareMT.aY.dO
end
section
open Set Geometry
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
theorem acAo
    {S T D : Set P2} (j : S → T) (hj : Function.Injective j)
    (hPL : ∃ f : P2 → P2, fF f S ∧ ∀ x : S, (j x : P2) = f x)
    (hD : c8 P2 D (frontier D)) (hDS : D ⊆ interior S) :
    ∃ (P : Set P2) (q : D ≃ₜ P),
      q.f8 ∧ c8 P2 P (frontier P) ∧ P ⊆ interior T ∧
      (∀ x : D, (q x : P2) = j ⟨x, interior_subset (hDS x.property)⟩) ∧
      (∀ x : S, (j x : P2) ∈ P ↔ (x : P2) ∈ D) ∧
      (∀ x : S, (j x : P2) ∈ interior P ↔ (x : P2) ∈ interior D) ∧
      (∀ x : S, (j x : P2) ∈ frontier P ↔ (x : P2) ∈ frontier D) ∧
      P = (fun x : S => (j x : P2)) '' (Subtype.val ⁻¹' D) := by
  obtain ⟨f, hf, hval⟩ := hPL
  have hfi : InjOn f S := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (hj (Subtype.ext
      ((hval ⟨x, hx⟩).trans (hxy.trans (hval ⟨y, hy⟩).symm))))
  obtain ⟨e, he, hev⟩ := hf.akI hfi
  obtain ⟨P, q, hq, hP, c4A, hqv, hmem, hint, cW⟩ :=
    aczR e he hD hDS
  have heq (x : S) : (e x : P2) = j x := (hev x).trans (hval x).symm
  have him : f '' S ⊆ T := by
    rintro z ⟨x, hx, rfl⟩
    rw [← hval ⟨x, hx⟩]
    exact (j ⟨x, hx⟩).property
  refine ⟨P, q, hq, hP, c4A.trans (interior_mono him), ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact (hqv x).trans (heq _)
  · intro x
    simpa only [heq] using hmem x
  · intro x
    simpa only [heq] using hint x
  · intro x
    simpa only [heq] using cW x
  · ext z
    constructor
    · intro hz
      let x := q.symm ⟨z, hz⟩
      refine ⟨⟨x, interior_subset (hDS x.property)⟩, x.property, ?_⟩
      exact (heq _).symm.trans ((hqv x).symm.trans
        (congrArg Subtype.val (q.apply_symm_apply ⟨z, hz⟩)))
    · rintro ⟨x, hx, rfl⟩
      simpa only [heq] using (hmem x).mpr hx
end PoincareMT.aY.dO
end
section
open Set Geometry aDv
namespace PoincareMT.aY.dO
inductive cXb
  | first | middle | last
  deriving DecidableEq
instance : Fintype cXb where
  elems := {.first, .middle, .last}
  complete := by intro i; cases i <;> simp
namespace bBA
local notation "P2" => (ℝ × ℝ)
local notation "I01" => Icc (0 : ℝ) 1
local notation "TR" => convexHull ℝ (range atV)
local notation "TL" => convexHull ℝ (range aON)
local notation "T" => (TR ∪ TL : Set P2)
local notation "Strip" => aef.source
local notation "Piece" => cXb
variable {SA SM SC : Set P2} {pA pL pR pC : I01 → P2}
  (s : bBA SA SM SC pA pL pR pC)
def aUK (_s : bBA SA SM SC pA pL pR pC) : Piece → Set P2
  | .first => SA
  | .middle => SM
  | .last => SC
def bRs : (i : Piece) → s.aUK i → T
  | .first => s.br0
  | .middle => s.ekd
  | .last => s.eER
def d0L : Bool → Strip → T
  | false => s.ekc
  | true => s.eke
theorem ngr (i : Piece) : Topology.IsEmbedding (s.bRs i) := by
  cases i with
  | first => exact s.embeddings.1
  | middle => exact s.embeddings.2.2.1
  | last => exact s.embeddings.2.2.2.2
theorem rCm (i : Bool) : Topology.IsEmbedding (s.d0L i) := by
  cases i with
  | false => exact s.embeddings.2.1
  | true => exact s.embeddings.2.2.2.1
theorem rCh (i : Piece) :
    ∃ f : P2 → P2, fF f (s.aUK i) ∧
      ∀ x : s.aUK i, (s.bRs i x : P2) = f x := by
  cases i with
  | first => exact s.acAr
  | middle => exact s.acAs
  | last => exact s.acAt
theorem acAu (i : Bool) :
    ∃ f : P2 → P2, fF f Strip ∧
      ∀ x : Strip, (s.d0L i x : P2) = f x := by
  cases i with
  | false => exact s.acAv
  | true => exact s.acAw
theorem ngs {i j : Piece} (hij : i ≠ j)
    (x : s.aUK i) (y : s.aUK j) :
    s.bRs i x ≠ s.bRs j y := by
  cases i <;> cases j
  · exact (hij rfl).elim
  · exact s.ngt x y
  · exact s.A_ne_C x y
  · exact (s.ngt y x).symm
  · exact (hij rfl).elim
  · exact s.rCl x y
  · exact (s.A_ne_C y x).symm
  · exact (s.rCl y x).symm
  · exact (hij rfl).elim
theorem acAp
    (hA : ∀ t, pA t ∈ frontier SA) (hL : ∀ t, pL t ∈ frontier SM)
    (hR : ∀ t, pR t ∈ frontier SM) (hC : ∀ t, pC t ∈ frontier SC)
    (i : Piece) (b : Bool) (x : s.aUK i) (y : Strip)
    (hxy : s.bRs i x = s.d0L b y) :
    (x : P2) ∈ frontier (s.aUK i) := by
  cases i <;> cases b
  · obtain ⟨t, ht, _⟩ := (s.iRK x y).mp hxy
    exact ht ▸ hA t
  · exact (s.rCj x y hxy).elim
  · obtain ⟨t, _, ht⟩ := (s.f8T y x).mp hxy.symm
    exact ht ▸ hL t
  · obtain ⟨t, ht, _⟩ := (s.f8U x y).mp hxy
    exact ht ▸ hR t
  · exact (s.rCk y x hxy.symm).elim
  · obtain ⟨t, _, ht⟩ := (s.iRL y x).mp hxy.symm
    exact ht ▸ hC t
theorem acAx (z : T) :
    (∃ i x, s.bRs i x = z) ∨ ∃ b x, s.d0L b x = z := by
  rcases s.cover.symm.subset (mem_univ z) with
    ((((⟨x, hx⟩ | ⟨x, hx⟩) | ⟨x, hx⟩) | ⟨x, hx⟩) | ⟨x, hx⟩)
  · exact Or.inl ⟨.first, x, hx⟩
  · exact Or.inr ⟨false, x, hx⟩
  · exact Or.inl ⟨.middle, x, hx⟩
  · exact Or.inr ⟨true, x, hx⟩
  · exact Or.inl ⟨.last, x, hx⟩
end bBA
end PoincareMT.aY.dO
end
section
open Set Geometry wZ
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
theorem aczP
    {S T X A B C QA QB QC : Set P2}
    (hS : c8 P2 S (frontier S)) (hST : S ⊆ interior T)
    (hA : c8 P2 A QA) (hB : c8 P2 B QB)
    (hC : c8 P2 C QC)
    (hAB : Disjoint A B) (hBC : Disjoint B C) (hAC : Disjoint A C)
    (hcover : ((A ∪ B) ∪ C) ∪ X = T) (hXS : Disjoint X S)
    (hQA : QA ⊆ frontier T ∪ X) (hQB : QB ⊆ frontier T ∪ X)
    (hQC : QC ⊆ frontier T ∪ X) :
    ∃ D : Set P2, (D = A ∨ D = B ∨ D = C) ∧ S ⊆ interior D ∧
      (∀ E ∈ ({A, B, C} : Set (Set P2)), E ≠ D → Disjoint E S) ∧
      ∃ H : m9 8 1 ≃ₜ (D \ interior S : Set P2), H.f8 ∧
        (∀ z : m9 8 1,
          depth 8 (z : P2) = -1 ↔ (H z : P2) ∈ frontier D) ∧
        ∀ z : m9 8 1,
          depth 8 (z : P2) = 1 ↔ (H z : P2) ∈ frontier S := by
  have hsub : S ⊆ A ∪ (B ∪ C) := by
    intro x hx
    have h := (hcover.symm.subset (interior_subset (hST hx))).resolve_right
      (fun hxX => disjoint_left.mp hXS hxX hx)
    simpa only [union_assoc] using h
  have kH : S ⊆ A ∨ S ⊆ B ∨ S ⊆ C := by
    have hi : A ∩ (B ∪ C) = ∅ := by
      rw [inter_union_distrib_left, (show A ∩ B = ∅ from hAB.eq_bot),
        (show A ∩ C = ∅ from hAC.eq_bot), union_empty]
    rcases bUP hS.isConnected.isPreconnected
      hA.isCompact.isClosed (hB.isCompact.isClosed.union hC.isCompact.isClosed)
      hsub hi (by simp) with hSA | hSBC
    · exact Or.inl hSA
    · exact Or.inr (bUP hS.isConnected.isPreconnected
        hB.isCompact.isClosed hC.isCompact.isClosed hSBC
        (show B ∩ C = ∅ from hBC.eq_bot) (by simp))
  have lU {D Q : Set P2} (hD : c8 P2 D Q)
      (hQ : Q ⊆ frontier T ∪ X) (hSD : S ⊆ D) : S ⊆ interior D := by
    rw [hD.aYn rfl]
    intro x hx
    refine ⟨hSD hx, ?_⟩
    intro hq
    rcases hQ hq with hxT | hxX
    · exact hxT.2 (hST hx)
    · exact disjoint_left.mp hXS hxX hx
  have selected : ∃ D : Set P2, (D = A ∨ D = B ∨ D = C) ∧
      c8 P2 D (frontier D) ∧ S ⊆ interior D := by
    rcases kH with hSA | hSB | hSC
    · exact ⟨A, Or.inl rfl, (hA.aGR rfl).symm ▸ hA,
        lU hA hQA hSA⟩
    · exact ⟨B, Or.inr (Or.inl rfl), (hB.aGR rfl).symm ▸ hB,
        lU hB hQB hSB⟩
    · exact ⟨C, Or.inr (Or.inr rfl), (hC.aGR rfl).symm ▸ hC,
        lU hC hQC hSC⟩
  obtain ⟨D, hD, hDf, hSD⟩ := selected
  obtain ⟨H, hH, hout, hin⟩ := dYu hS hDf hSD
    (show (0 : ℝ) < 1 by norm_num) (show (2 : ℝ) * 1 < 8 by norm_num)
  refine ⟨D, hD, hSD, ?_, H, hH, hout, hin⟩
  intro E hE hne
  have hE' : E = A ∨ E = B ∨ E = C := by
    simpa only [mem_insert_iff, mem_singleton_iff] using hE
  have hED : Disjoint E D := by
    rcases hD with rfl | rfl | rfl <;> rcases hE' with rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact hAB.symm
    · exact hAC.symm
    · exact hAB
    · exact (hne rfl).elim
    · exact hBC.symm
    · exact hAC
    · exact hBC
    · exact (hne rfl).elim
  exact hED.mono Subset.rfl (hSD.trans interior_subset)
end PoincareMT.aY.dO
end
section
open Set Geometry wZ
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "I" => Icc (0 : ℝ) 1
local notation "Sq" => (I ×ˢ I : Set P2)
theorem gUi.aczq
    {F X ι : Type*} [Qb F] [Qc ℝ F]
    [FiniteDimensional ℝ F] [Qd X]
    {e : ι → Qa X F}
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz F)
    {S T : Set P2} {D : dYY S T} (C : gUi D)
    (f : Fin 2 → P2 → X) (hf : ∀ j, e5 e (f j) Sq)
    (hleft : ∀ t : I, f 0 (0, t) = f 1 (0, t))
    (hright : ∀ t : I, f 0 (1, t) = f 1 (1, t)) :
    ∃ g : P2 → X, e5 e g (T \ interior S) ∧
      (∀ j (z : Sq), g (C.chart j z) = f j z) ∧
      g '' (T \ interior S) = f 0 '' Sq ∪ f 1 '' Sq := by
  classical
  have yQ (j : Fin 2) : ∃ q : P2 → P2,
      fF q (D.disk j) ∧
      ∀ z : D.disk j, ((C.chart j).symm z : P2) = q z := (C.bno j).symm
  choose q hq abR using yQ
  have aiE (j : Fin 2) : ∃ K : SimplicialComplex ℝ P2,
      K.faces.Finite ∧ K.space = D.disk j ∧
      e5 e (f j ∘ q j) K.space := by
    obtain ⟨K, hK, hKs, bG5⟩ := hq j
    refine ⟨K, hK, hKs, (hf j).afH K hK
      ⟨K, hK, rfl, bG5⟩ ?_⟩
    intro x hx
    rw [← abR j ⟨x, hKs.subset hx⟩]
    exact ((C.chart j).symm ⟨x, hKs.subset hx⟩).property
  choose K hK hKs hPL using aiE
  have hagree : ∀ x ∈ (K 0).space, x ∈ (K 1).space →
      (f 0 ∘ q 0) x = (f 1 ∘ q 1) x := by
    intro x hx₀ hx₁
    let z := (C.chart 0).symm ⟨x, (hKs 0).subset hx₀⟩
    have aap : q 1 x = z := (abR 1 ⟨x, (hKs 1).subset hx₁⟩).symm.trans
      (congrArg Subtype.val (C.q3o ((hKs 0).subset hx₀)
        ((hKs 1).subset hx₁))).symm
    have iY4 : (z : P2).1 = 0 ∨ (z : P2).1 = 1 := by
      apply (C.gUk z).mp
      simpa only [z, Homeomorph.apply_symm_apply] using (hKs 1).subset hx₁
    change f 0 (q 0 x) = f 1 (q 1 x)
    rw [← abR 0 ⟨x, (hKs 0).subset hx₀⟩, aap]
    change f 0 z = f 1 z
    rcases iY4 with hz | hz
    · rw [show (z : P2) = (0, z.val.2) from Prod.ext hz rfl]
      exact hleft ⟨z.val.2, z.property.2⟩
    · rw [show (z : P2) = (1, z.val.2) from Prod.ext hz rfl]
      exact hright ⟨z.val.2, z.property.2⟩
  obtain ⟨g, hg, hg₀, hg₁⟩ := dO.bJ8
    lV (K 0) (K 1) (hK 0) (hK 1) (hPL 0) (hPL 1) hagree
  have oL : (K 0).space ∪ (K 1).space = T \ interior S := by
    rw [hKs 0, hKs 1, D.cMr]
  have hval (j : Fin 2) (z : Sq) : g (C.chart j z) = f j z := by
    have hj : EqOn g (f j ∘ q j) (K j).space := by fin_cases j <;> assumption
    rw [hj ((hKs j).symm.subset (C.chart j z).property)]
    change f j (q j (C.chart j z)) = f j z
    rw [← abR j (C.chart j z), Homeomorph.symm_apply_apply]
  refine ⟨g, oL ▸ hg, hval, ?_⟩
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases D.cMr.symm.subset hx with hx | hx
    · let z := (C.chart 0).symm ⟨x, hx⟩
      exact Or.inl ⟨z, z.property, (hval 0 z).symm.trans
        (congrArg g (congrArg Subtype.val ((C.chart 0).apply_symm_apply ⟨x, hx⟩)))⟩
    · let z := (C.chart 1).symm ⟨x, hx⟩
      exact Or.inr ⟨z, z.property, (hval 1 z).symm.trans
        (congrArg g (congrArg Subtype.val ((C.chart 1).apply_symm_apply ⟨x, hx⟩)))⟩
  · rintro (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
    · exact ⟨C.chart 0 ⟨z, hz⟩,
        D.cMr.subset (Or.inl (C.chart 0 ⟨z, hz⟩).property), hval 0 ⟨z, hz⟩⟩
    · exact ⟨C.chart 1 ⟨z, hz⟩,
        D.cMr.subset (Or.inr (C.chart 1 ⟨z, hz⟩).property), hval 1 ⟨z, hz⟩⟩
end PoincareMT.aY.dO
end
section
open Set Geometry
namespace PoincareMT.aY.dO
open aef
local notation "P2" => (ℝ × ℝ)
local notation "I" => Icc (0 : ℝ) 1
local notation "Sq" => (I ×ˢ I : Set P2)
theorem aczy
    {T Q S K L : Set P2} (hT : c8 P2 T Q) (hQS : Q ⊆ S)
    (c : Bool → P2 → P2)
    (hQ : ∀ i z, z ∈ source → (c i z ∈ Q ↔ z.1 = 0))
    (hKL : Disjoint K L)
    (hcover : (c false '' source ∪ c true '' source) ∪ (K ∪ L) = S)
    (sign : Bool → Bool)
    (kS : ∀ i, K ∩ (c i '' source) = c i '' arm (adl (sign i)))
    (H : Sq ≃ₜ K) (hH : H.f8)
    (hHQ : ∀ z : Sq, (H z : P2) ∈ Q ↔ (z : P2).2 = 0)
    (hleft : ∀ t : I, (H ⟨(0, t), by norm_num, t.property⟩ : P2) =
      c false (t, adl (sign false)))
    (hright : ∀ t : I, (H ⟨(1, t), by norm_num, t.property⟩ : P2) =
      c true (t, adl (sign true))) :
    let a := c false (0, adl (sign false))
    let b := c true (0, adl (sign true))
    let V := (L ∩ Q) ∪ (c false '' dIZ 0 ∪ c true '' dIZ 0)
    a ≠ b ∧ c8 ℝ V {a, b} ∧
      (K ∩ Q) ∪ V = Q ∧ (K ∩ Q) ∩ V = {a, b} ∧
      ∃ q : I ≃ₜ (K ∩ Q : Set P2), q.f8 ∧
        ∀ t : I, (q t : P2) = H ⟨(t, 0), t.property, by norm_num⟩ := by
  let a := c false (0, adl (sign false))
  let b := c true (0, adl (sign true))
  let U := K ∩ Q
  let V := (L ∩ Q) ∪ (c false '' dIZ 0 ∪ c true '' dIZ 0)
  have acH (i : Bool) : adl (sign i) ∈ Icc (-1 : ℝ) 1 := by
    cases sign i <;> norm_num [adl]
  have hl : (H ⟨(0, 0), by norm_num, by norm_num⟩ : P2) = a := hleft 0
  have hr : (H ⟨(1, 0), by norm_num, by norm_num⟩ : P2) = b := hright 0
  have hab : a ≠ b := by
    intro he
    have hh := H.injective (Subtype.ext (hl.trans (he.trans hr.symm)))
    have hf := congrArg (fun z : Sq ↦ (z : P2).1) hh
    norm_num at hf
  obtain ⟨hU, q, hq, abR⟩ := aczw H hH hHQ
  rw [hl, hr] at hU
  have j6 (i : Bool) : (c i '' source) ∩ Q = c i '' dIZ 0 := by
    ext x
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hzQ⟩
      exact ⟨z, ⟨(hQ i z hz).mp hzQ, hz.2⟩, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      have hzS : z ∈ source := abhu (0 : I) hz
      exact ⟨⟨z, hzS, rfl⟩, (hQ i z hzS).mpr hz.1⟩
  have harm (i : Bool) : (c i '' arm (adl (sign i))) ∩ Q =
      {c i (0, adl (sign i))} := by
    ext x
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hzQ⟩
      have hzS : z ∈ source := ⟨hz.1, hz.2.symm ▸ acH i⟩
      have hz0 := (hQ i z hzS).mp hzQ
      exact congrArg (c i) (Prod.ext hz0 hz.2)
    · rintro rfl
      exact ⟨⟨(0, adl (sign i)), ⟨by norm_num, rfl⟩, rfl⟩,
        (hQ i _ ⟨by norm_num, acH i⟩).mpr rfl⟩
  have huv : U ∪ V = Q := by
    ext x
    constructor
    · rintro (hx | hx | hx | hx)
      · exact hx.2
      · exact hx.2
      · exact ((j6 false).symm.subset hx).2
      · exact ((j6 true).symm.subset hx).2
    · intro hx
      rcases hcover.symm.subset (hQS hx) with (hx0 | hx1) | hxK | hxL
      · exact Or.inr (Or.inr (Or.inl ((j6 false).subset ⟨hx0, hx⟩)))
      · exact Or.inr (Or.inr (Or.inr ((j6 true).subset ⟨hx1, hx⟩)))
      · exact Or.inl ⟨hxK, hx⟩
      · exact Or.inr (Or.inl ⟨hxL, hx⟩)
  have hinter : U ∩ V = {a, b} := by
    ext x
    constructor
    · rintro ⟨hxU, hxL | hx0 | hx1⟩
      · exact (disjoint_left.mp hKL hxU.1 hxL.1).elim
      · exact Or.inl ((harm false).subset
          ⟨(kS false).subset ⟨hxU.1, ((j6 false).symm.subset hx0).1⟩, hxU.2⟩)
      · exact Or.inr ((harm true).subset
          ⟨(kS true).subset ⟨hxU.1, ((j6 true).symm.subset hx1).1⟩, hxU.2⟩)
    · rintro (rfl | rfl)
      · exact ⟨hU.1 (Or.inl rfl), Or.inr (Or.inl
          ⟨(0, adl (sign false)), ⟨rfl, acH false⟩, rfl⟩)⟩
      · exact ⟨hU.1 (Or.inr rfl), Or.inr (Or.inr
          ⟨(0, adl (sign true)), ⟨rfl, acH true⟩, rfl⟩)⟩
  obtain ⟨W, hW, hUW, hiW⟩ := hT.bG2 hU inter_subset_right hab
  have hWV : W = V := by
    apply Subset.antisymm
    · intro x hx
      rcases huv.symm.subset (hUW.subset (Or.inr hx)) with hxU | hxV
      · exact (hinter.symm.subset (hiW.subset ⟨hxU, hx⟩)).2
      · exact hxV
    · intro x hx
      rcases hUW.symm.subset (huv.subset (Or.inr hx)) with hxU | hxW
      · exact (hiW.symm.subset (hinter.subset ⟨hxU, hx⟩)).2
      · exact hxW
  refine ⟨hab, ?_, huv, hinter, q, hq, abR⟩
  simpa only [hWV] using hW
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology unitInterval
namespace PoincareMT.aY.dO.Annuli
open Classical in
structure aH5
    {E X ι : Type*} [Qb E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Qd X]
    (e : ι → Qa X (Fin 3 → ℝ))
    (f : E → X) (S Q : Set E) (R : Set X) where
  source : SimplicialComplex ℝ E
  a9B : source.faces.Finite
  ayU : source.space = S
  graph : SimplicialComplex ℝ E
  ae4 : graph.space ≃ₜ graph.space
  finite : graph.faces.Finite
  space : graph.space = aac f S
  dI9 : ae4.f8
  abdn : ae4.symm.f8
  involutive : Function.Involutive ae4
  free : ∀ x : graph.space, (ae4 x : E) ≠ x
  value : ∀ x : graph.space, f (ae4 x) = f x
  unique : ∀ (x : graph.space) (y : E), y ∈ S → (x : E) ≠ y →
    f x = f y → y = (ae4 x : E)
  gaW : ∀ x : graph.space, (ae4 x : E) ∈ Q ↔ (x : E) ∈ Q
  abdo : ∀ a ∈ graph.faces, a.card ≤ 2
  degree : ∀ v : graph.vertices, (graph.lJ.pZ.neighborSet v).ncard =
    if (v : E) ∈ Q then 1 else 2
  rim : graph.space ∩ Q = Subtype.val '' {v : graph.vertices |
    (graph.lJ.pZ.neighborSet v).ncard = 1}
  pieces : graph.lJ.pZ.ConnectedComponent → Set E
  mate : Equiv.Perm graph.lJ.pZ.ConnectedComponent
  dsM : Finite graph.lJ.pZ.ConnectedComponent
  geometric : ∀ A, pieces A = A.toSimpleGraph.akK (fun v => (v.val : E))
  cover : graph.space = ⋃ A, pieces A
  disjoint : Pairwise (fun A B => Disjoint (pieces A) (pieces B))
  topology : ∀ A, Qe (pieces A) ∧ IsConnected (pieces A) ∧
    IsClopen ((Subtype.val : graph.space → E) ⁻¹' pieces A)
  models : ∀ A, c8 ℝ (pieces A) (pieces A ∩ Q) ∨
    ∃ (n : ℕ) (P : Polygon E (n + 3)), Function.Injective P ∧
      P.vH ∧ P.boundary ℝ = pieces A ∧ Disjoint (pieces A) Q
  eDs : Function.Involutive mate
  bU3 : ∀ A (x : graph.space), (x : E) ∈ pieces A ↔
    (ae4 x : E) ∈ pieces (mate A)
  gU1 : ∀ A, f '' pieces (mate A) = f '' pieces A
  abdp : ∀ A B, A ≠ B → mate A ≠ B →
    Disjoint (f '' pieces A) (f '' pieces B)
  interval : ∀ A, c8 ℝ (pieces A) (pieces A ∩ Q) →
    mate A ≠ A ∧
    ∃ (alpha : I ≃ₜ pieces A) (beta : I ≃ₜ pieces (mate A)) (arc : ℝ → X),
      alpha.f8 ∧ beta.f8 ∧
      (∀ u : I, ∃ hx : (alpha u : E) ∈ graph.space,
        (beta u : E) = (ae4 ⟨alpha u, hx⟩ : E)) ∧
      pieces A ∩ Q = {(alpha 0 : E), (alpha 1 : E)} ∧
      pieces (mate A) ∩ Q = {(beta 0 : E), (beta 1 : E)} ∧
      IsEmbedding (fun u : I => arc u) ∧
      e5 e arc (Icc (0 : ℝ) 1) ∧
      (∀ u : I, arc u = f (alpha u) ∧ arc u = f (beta u)) ∧
      (∀ x ∈ S, f x ∈ range (fun u : I => arc u) ↔
        x ∈ pieces A ∪ pieces (mate A)) ∧
      (∀ u : I, arc u ∈ frontier R ↔ u = 0 ∨ u = 1) ∧
      ∀ u : I, u ≠ 0 → u ≠ 1 → arc u ∈ interior R
  crossings : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → f x = f y →
    Nonempty (arZ e f S R x y)
theorem krY
    {E X ι : Type*} [Qb E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Qd X] [T2Space X]
    {e : ι → Qa X (Fin 3 → ℝ)} {f : E → X} {R : Set X}
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz (Fin 3 → ℝ))
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (Q : Set E)
    (hf : e5 e f K.space) (hR : MapsTo f K.space R)
    (hclosed : IsClosed (aac f K.space))
    (kZ : ∀ x ∈ K.space, f x ∈ frontier R ↔ x ∈ Q)
    (mD : ∀ x ∈ K.space, ∀ y ∈ K.space, x ≠ y → f x = f y →
      Nonempty (arZ e f K.space R x y))
    (hunique : ∀ x ∈ K.space, ∀ y ∈ K.space, ∀ z ∈ K.space,
      x ≠ y → x ≠ z → f x = f y → f x = f z → y = z) :
    Nonempty (aH5 e f K.space Q R) := by
  obtain ⟨G, ae4, hG, hGs, hp, bO3, hp2, hfree, hvalue, avi, hprim,
    hcard, hdegree, lW⟩ :=
    acyz he K hK Q hf hR hclosed kZ mD hunique
  obtain ⟨pieces, mate, hfin, ow, hcover, hdis, htop, ayf, hm2,
    hmem, himage, gTr, afn⟩ :=
    acyB hf hR kZ G ae4 hG hGs hp hp2
      (fun x h => hfree x (congrArg Subtype.val h)) (fun x => (hvalue x).symm)
      avi hprim hcard hdegree lW
  exact ⟨⟨K, hK, rfl, G, ae4, hG, hGs, hp, bO3, hp2, hfree, hvalue, avi, hprim,
    hcard, hdegree, lW, pieces, mate, hfin, ow, hcover, hdis, htop, ayf,
    hm2, hmem, himage, gTr, afn, mD⟩⟩
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace Geometry.aaU
local notation "V3" => (Fin 3 → ℝ)
variable {U V M ι : Type*}
  [Qb U] [Qc ℝ U]
  [Qb V] [Qc ℝ V] [FiniteDimensional ℝ V]
  [Qd M]
  {e : ι → Qa M V3} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M}
theorem Step.acw9
    {s t : Stage e S f r C} (step : Step s t)
    {K : SimplicialComplex ℝ V} (hK : K.faces.Finite)
    (cwQ : ∀ c ∈ K.faces, c.card ≤ 3)
    (A : SimplicialComplex ℝ V) (bXi : ∀ c ∈ A.faces, c.card ≤ 2)
    {n : ℕ} (order : Fin n → K.faces) (horder : Function.Bijective order)
    (aeP : ∀ i k, (order k).val ⊂ (order i).val → k < i)
    (zW : ∀ i k, k < i → (order i).val ∈ A.faces → (order k).val ∈ A.faces)
    (P : ℕ → SimplicialComplex ℝ V)
    (hP : ∀ k, P k ≤ K ∧
      (P k).faces = {a | ∃ i : Fin n, i.val < k ∧ (order i).val = a})
    (hsucc : ∀ i : Fin n, (P (i.val + 1)).space = (P i.val).space ∪
      convexHull ℝ ((order i).val : Set V))
    (boundary : Fin n → Bool)
    (fq : ∀ i, boundary i = true ↔ (order i).val ∈ A.faces)
    (Q : Fin n → Qa t.Carrier V3)
    (B : Fin n → Qa s.Carrier V3)
    (J : Fin n → SimplicialComplex ℝ V3)
    (hQ : ∀ i k, (t.charts k).symm.trans (Q i) ∈ jz V3)
    (hval : ∀ i z, Q i z = B i (step.projection (step.inclusion z)))
    (hmaps : ∀ i, MapsTo (step.projection ∘ step.inclusion) (Q i).source (B i).source)
    (U : K.faces → Set t.Carrier) (hUQ : ∀ i, U (order i) ⊆ (Q i).source)
    {R wS : Set M} {a3C : Set V}
    (states : ℕ → c5B t K U R wS a3C)
    (motions : ∀ i : Fin n,
      bjO step K (P i.val) (P (i.val + 1)) (states i.val).map
        (Q i) (B i) (J i) U R wS (boundary i))
    (bW0 : ∀ i : Fin n,
      (states (i.val + 1)).map = (motions i).ambient 1 ∘ (states i.val).map)
    (aBd : ∀ i k, i ≤ k → k ≤ n →
      EqOn (states k).map (states i).map (P i).space)
    (hcell : ∀ a : K.faces, InjOn ((step.projection ∘ step.inclusion) ∘ (states n).map)
      (convexHull ℝ (a.val : Set V))) :
    {z : V × V | z.1 ∈ K.space ∧ z.2 ∈ K.space ∧ z.1 ≠ z.2 ∧
      step.projection (step.inclusion ((states n).map z.1)) =
        step.projection (step.inclusion ((states n).map z.2)) ∧
      ∃ a ∈ K.faces, a.card ≤ 2 ∧
        (z.1 ∈ convexHull ℝ (a : Set V) ∨ z.2 ∈ convexHull ℝ (a : Set V))}.Finite := by
  let p : V → s.Carrier := (step.projection ∘ step.inclusion) ∘ (states n).map
  let ordered (i k : Fin n) : Set (V × V) :=
    {z | k < i ∧ ((order i).val.card ≤ 2 ∨ (order k).val.card ≤ 2) ∧
      z.1 ∈ intrinsicInterior ℝ (convexHull ℝ ((order i).val : Set V)) ∧
      z.1 ∉ (P i.val).space ∧
      z.2 ∈ convexHull ℝ ((order k).val : Set V) ∧ p z.1 = p z.2}
  have hinj (l : ℕ) : InjOn (states l).map K.space := by
    intro x hx y hy hxy
    have heq : (⟨x, hx⟩ : K.space) = ⟨y, hy⟩ := (states l).embedding.injective hxy
    exact congrArg Subtype.val heq
  have hfinite (i k : Fin n) : (ordered i k).Finite := by
    by_cases hki : k < i
    · by_cases cQ : (order i).val.card ≤ 2 ∨ (order k).val.card ≤ 2
      · have dFk : (order k).val ∈ (P i.val).faces :=
          (hP i.val).2.symm.subset ⟨k, hki, rfl⟩
        let old : (P i.val).faces := ⟨(order k).val, dFk⟩
        have hmarked : boundary i = true →
            (order i).val ∈ A.faces ∧ old.val ∈ A.faces := by
          intro hb
          have hiA := (fq i).mp hb
          exact ⟨hiA, zW i k hki hiA⟩
        have hnext : EqOn (states n).map ((motions i).ambient 1 ∘ (states i.val).map)
            (P (i.val + 1)).space := by
          intro x hx
          exact (aBd (i.val + 1) n (by omega) le_rfl hx).trans
            (congrFun (bW0 i) x)
        have mPs := (motions i).mOT hK (hP i.val).1
          (order i).property (hsucc i) (states i.val).bnz (hinj i.val) (hinj n)
          (hQ i) (fun x hx => hUQ i ((states i.val).retained (order i) hx))
          (hval i) (hmaps i) (aBd i.val n i.isLt.le le_rfl) hnext
          cwQ A bXi old hmarked (Or.inr cQ) (hcell (order k))
        apply mPs.subset
        intro z hz
        exact ⟨intrinsicInterior_subset hz.2.2.1,
          hz.2.2.2.1, hz.2.2.2.2.1, hz.2.2.2.2.2⟩
      · exact finite_empty.subset (fun _ hz => False.elim (cQ hz.2.1))
    · exact finite_empty.subset (fun _ hz => False.elim (hki hz.1))
  have hunion : (⋃ i, ⋃ k, ordered i k ∪ Prod.swap '' ordered i k).Finite :=
    Set.finite_iUnion fun i => Set.finite_iUnion fun k =>
      (hfinite i k).union ((hfinite i k).image Prod.swap)
  apply hunion.subset
  intro z hz
  obtain ⟨i, k, x, y, hki, hswap, hx, hy, ajL, _, hpair⟩ :=
    SimplicialComplex.gTF hK order horder aeP P
      (fun l => (hP l).2) hcell hz.1 hz.2.1 hz.2.2.1 hz.2.2.2.1
  have cQ : (order i).val.card ≤ 2 ∨ (order k).val.card ≤ 2 := by
    obtain ⟨a, ha, cLP, hza⟩ := hz.2.2.2.2
    have hbound {l : Fin n} {w : V}
        (hw : w ∈ intrinsicInterior ℝ (convexHull ℝ ((order l).val : Set V)))
        (hwa : w ∈ convexHull ℝ (a : Set V)) : (order l).val.card ≤ 2 :=
      (Finset.card_le_card
        (K.aIr (order l).property ha hw hwa)).trans cLP
    rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hza.elim (fun h => Or.inl (hbound hx h)) (fun h => Or.inr (hbound hy h))
    · exact hza.elim (fun h => Or.inr (hbound hy h)) (fun h => Or.inl (hbound hx h))
  have aj4 : (x, y) ∈ ordered i k :=
    ⟨hki, cQ, hx, ajL, intrinsicInterior_subset hy, hpair⟩
  refine mem_iUnion₂.mpr ⟨i, k, ?_⟩
  rcases hswap with ⟨hxz, hyz⟩ | ⟨hxz, hyz⟩
  · exact Or.inl ((show (x, y) = z from Prod.ext hxz hyz) ▸ aj4)
  · exact Or.inr ⟨(x, y), aj4, Prod.ext hyz hxz⟩
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli
theorem acps
    {E X ι : Type*} [Qd E] [T2Space E]
    [Qd X] [T2Space X]
    {e : ι → Qa X (Fin 3 → ℝ)} {f : E → X}
    {S₀ S₁ : Set E} {R : Set X} {x y : E}
    (hS₀ : Qe S₀) (hS₁ : Qe S₁) (hdis : Disjoint S₀ S₁)
    (hf : ContinuousOn f (S₀ ∪ S₁)) (bQT : InjOn f S₀) (bK5 : InjOn f S₁)
    (hx : x ∈ S₀) (hy : y ∈ S₁) (hxy : f x = f y)
    (T : Qa X (Fin 3 → ℝ)) (hxT : f x ∈ T.source)
    (lV : ∀ i, (e i).symm.trans T ∈ jz (Fin 3 → ℝ))
    (fO : ∀ z ∈ T.source, z ∈ f '' S₀ ↔ T z 0 = 0 ∧ z ∈ R)
    (kJ : ∀ z ∈ T.source, z ∈ f '' S₁ ↔ T z 1 = 0 ∧ z ∈ R)
    (wD : T.source ⊆ interior R ∨
      ((∀ z ∈ T.source, z ∈ R ↔ 0 ≤ T z 2) ∧
        ∀ z ∈ T.source, z ∈ frontier R ↔ T z 2 = 0)) :
    Nonempty (arZ e f (S₀ ∪ S₁) R x y) := by
  let A := S₀ ∩ f ⁻¹' T.source
  let B := S₁ ∩ f ⁻¹' T.source
  have aEU : IsOpen ((Subtype.val : (S₀ ∪ S₁ : Set E) → E) ⁻¹' S₀) := by
    have heq : (Subtype.val : (S₀ ∪ S₁ : Set E) → E) ⁻¹' S₀ =
        ((Subtype.val : (S₀ ∪ S₁ : Set E) → E) ⁻¹' S₁)ᶜ := by
      ext z
      exact ⟨fun hz hh => disjoint_left.mp hdis hz hh,fun hz => z.property.resolve_right hz⟩
    rw [heq]
    exact (hS₁.isClosed.preimage continuous_subtype_val).isOpen_compl
  have bkR : IsOpen ((Subtype.val : (S₀ ∪ S₁ : Set E) → E) ⁻¹' S₁) := by
    have heq : (Subtype.val : (S₀ ∪ S₁ : Set E) → E) ⁻¹' S₁ =
        ((Subtype.val : (S₀ ∪ S₁ : Set E) → E) ⁻¹' S₀)ᶜ := by
      ext z
      exact ⟨fun hz hh => disjoint_left.mp hdis hh hz,fun hz => z.property.resolve_left hz⟩
    rw [heq]
    exact (hS₀.isClosed.preimage continuous_subtype_val).isOpen_compl
  have neF : IsEmbedding (fun z : S₀ => f z) := by
    let : CompactSpace S₀ := isCompact_iff_compactSpace.mp hS₀
    exact ((hf.mono subset_union_left).domRestrict.isClosedEmbedding
      (fun z w h => Subtype.ext (bQT z.property w.property h))).isEmbedding
  have neG : IsEmbedding (fun z : S₁ => f z) := by
    let : CompactSpace S₁ := isCompact_iff_compactSpace.mp hS₁
    exact ((hf.mono subset_union_right).domRestrict.isClosedEmbedding
      (fun z w h => Subtype.ext (bK5 z.property w.property h))).isEmbedding
  refine ⟨{
    chart := T, left := A, right := B,
    b7Z := fun _ hz => Or.inl hz.1,
    b70 := fun _ hz => Or.inr hz.1,
    bEg := aEU.inter (T.open_source.preimage hf.domRestrict),
    bEh := bkR.inter (T.open_source.preimage hf.domRestrict),
    disjoint := hdis.mono inter_subset_left inter_subset_left,
    labels := Or.inl ⟨⟨hx,hxT⟩,⟨hy,show f y ∈ T.source from hxy ▸ hxT⟩⟩,
    point := hxT,
    brY := neF.comp (IsEmbedding.inclusion inter_subset_left),
    brZ := neG.comp (IsEmbedding.inclusion inter_subset_left),
    aS1 := by ext z; exact or_and_right,
    compatible := lV,
    blR := ?_, blS := ?_, region := wD }⟩
  · intro z hz
    rw [←fO z hz]
    constructor
    · exact fun h => image_mono inter_subset_left h
    · rintro ⟨a,ha,haz⟩
      exact ⟨a,⟨ha,show f a ∈ T.source from haz.symm ▸ hz⟩,haz⟩
  · intro z hz
    rw [←kJ z hz]
    constructor
    · exact fun h => image_mono inter_subset_left h
    · rintro ⟨a,ha,haz⟩
      exact ⟨a,⟨ha,show f a ∈ T.source from haz.symm ▸ hz⟩,haz⟩
end PoincareMT.aY.dO.Annuli
end
section
open Set Geometry wZ
namespace PoincareMT.aY
noncomputable def bVk (x : ℝ × ℝ) : ℝ :=
  min (1 - depth 8 x) (1 + depth 8 x)
theorem i2G : Qf bVk :=
  (continuous_const.sub (f87 8)).min
    (continuous_const.add (f87 8))
theorem acsz
    (K : SimplicialComplex ℝ (ℝ × ℝ)) (hK : K.faces.Finite) :
    fF bVk K.space := by
  have hd := dO.q3N K hK 8
  have hconst := (K.wY
    (ContinuousAffineMap.const ℝ (ℝ × ℝ) (1 : ℝ))).afb hK
  exact (hconst.sub hd).min (hconst.add hd)
theorem rAf {x : ℝ × ℝ} (hx : x ∈ m9 8 1) :
    0 ≤ bVk x := by
  have hb := arO.mp hx
  exact le_min (by linarith [hb.2]) (by linarith [hb.1])
theorem gei {x : ℝ × ℝ} (hx : x ∈ m9 8 1) :
    bVk x = 0 ↔ x ∈ frontier (m9 8 1) := by
  rw [dhg (by norm_num) (by norm_num) hx]
  by_cases hd : 0 ≤ depth 8 x
  · rw [bVk, min_eq_left (by linarith), abs_of_nonneg hd]
    constructor <;> intro h <;> linarith
  · rw [bVk, min_eq_right (by linarith), abs_of_neg (lt_of_not_ge hd)]
    constructor <;> intro h <;> linarith
end PoincareMT.aY
end
section
open Set Geometry wZ
namespace PoincareMT.aY
open PoincareMT.aY.dO
local notation "Ann" => m9 8 1
local notation "Circle" => AddCircle (4 * (8 : ℝ))
theorem acq2 (b : Bool) :
    Function.Injective (ab3 b) := by
  intro z w h
  have hh := cVJ (L := 8) (d := 1) (by norm_num) (by norm_num)
    (a₁ := (z, ⟨if b then 1 else -1, by cases b <;> norm_num⟩))
    (a₂ := (w, ⟨if b then 1 else -1, by cases b <;> norm_num⟩))
    (congrArg Subtype.val h)
  exact congrArg Prod.fst hh
end PoincareMT.aY
end
section
open Set Geometry wZ
namespace PoincareMT.aY.dO.Annuli.cFi
local notation "P2" => (ℝ × ℝ)
local notation "I" => Icc (0 : ℝ) 1
local notation "Rect" => (I ×ˢ I : Set P2)
local notation "Ann" => m9 (2 : ℝ) (1 / 8)
noncomputable def b8j : P2 →ᴬ[ℝ] P2 :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap.prod
    ((4 : ℝ) • (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap +
      ContinuousAffineMap.const ℝ P2 (1 / 2))
theorem aco2 (p : P2) : b8j p = (p.1,4 * p.2 + 1 / 2) := rfl
theorem ryy
    {V X ι : Type*} [Qb V] [Qc ℝ V]
    [FiniteDimensional ℝ V] [Qd X] [T2Space X]
    {e : ι → Qa X V}
    (hcover : ∀ x : X, ∃ i, x ∈ (e i).source)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V)
    (f : Fin 8 → P2 → X) (hf : ∀ i, e5 e (f i) Rect)
    (hfi : ∀ i, InjOn (f i) Rect)
    (ajN : ∀ i j : Fin 8, i.val + 1 = j.val → ∀ t ∈ I, f i (1,t) = f j (0,t))
    (lZ : ∀ t ∈ I, f 7 (1,t) = f 0 (0,t))
    (kS : ∀ i j : Fin 8, i.val + 1 = j.val →
      (f i '' Rect) ∩ (f j '' Rect) = f i '' ({1} ×ˢ I))
    (j6 : (f 0 '' Rect) ∩ (f 7 '' Rect) = f 0 '' ({0} ×ˢ I))
    (acH : ∀ i j : Fin 8, i.val + 1 < j.val →
      ¬ (i = 0 ∧ j = 7) → Disjoint (f i '' Rect) (f j '' Rect)) :
    ∃ g : P2 → X, e5 e g Ann ∧
      Topology.IsEmbedding (fun x : Ann => g x) ∧
      g '' Ann = ⋃ i, f i '' Rect ∧
      (∀ i (s : ℝ), s ∈ Icc (i.val : ℝ) (i.val + 1) →
        ∀ u : Icc (-(1 / 8 : ℝ)) (1 / 8),
        g (aen 2 (by norm_num) ((s : AddCircle (4 * (2 : ℝ))),u)) =
          f i (s - i.val,4 * (u : ℝ) + 1 / 2)) ∧
      g '' frontier (_root_.dO.aeD 2 (-(1 / 8))) =
        ⋃ i, f i '' (I ×ˢ {0}) ∧
      g '' frontier (_root_.dO.aeD 2 (1 / 8)) =
        ⋃ i, f i '' (I ×ˢ {1}) := by
  obtain ⟨σ,hσ,hvalue,himage,_⟩ := aco3 hcover lV f hf ajN
  have abD := aco4 f σ hfi ajN lZ kS j6 acH hvalue
  have jU : MapsTo b8j (rectangle (4 * (2 : ℝ)) (1 / 8))
      (Icc (0 : ℝ) 8 ×ˢ I) := by
    intro p hp
    change p.1 ∈ Icc 0 8 ∧ 4 * p.2 + 1 / 2 ∈ I
    exact ⟨by convert hp.1 using 1; norm_num,⟨by linarith [hp.2.1],by linarith [hp.2.2]⟩⟩
  have aco5 : b8j '' rectangle (4 * (2 : ℝ)) (1 / 8) =
      Icc (0 : ℝ) 8 ×ˢ I := by
    apply Subset.antisymm (image_subset_iff.mpr jU)
    intro p hp
    exact ⟨(p.1,(p.2 - 1 / 2) / 4),
      ⟨by convert hp.1 using 1; norm_num,by constructor <;> linarith [hp.2.1,hp.2.2]⟩,
      Prod.ext rfl (by dsimp [b8j]; ring)⟩
  have hball := (aa2 (by norm_num : (0 : ℝ) < 4 * 2)).prod
    (aa2 (by norm_num : -(1 / 8 : ℝ) < 1 / 8))
  obtain ⟨_,_,_,_,_,_,⟨_,⟨K,hK,hKs,_⟩,_⟩,_⟩ := hball
  change K.space = rectangle (4 * (2 : ℝ)) (1 / 8) at hKs
  have hφ : e5 e (σ ∘ b8j)
      (rectangle (4 * (2 : ℝ)) (1 / 8)) := by
    have h := hσ.afH K hK
      ⟨K,hK,rfl,K.wY b8j⟩
      (fun _ hx => jU (hKs ▸ hx))
    exact hKs ▸ h
  let : Fact (0 < 4 * (2 : ℝ)) := ⟨by norm_num⟩
  have iNh : ∀ x ∈ rectangle (4 * (2 : ℝ)) (1 / 8),
      ∀ y ∈ rectangle (4 * (2 : ℝ)) (1 / 8),
      (σ ∘ b8j) x = (σ ∘ b8j) y ↔
        x.2 = y.2 ∧ (x.1 : AddCircle (4 * (2 : ℝ))) = (y.1 : AddCircle (4 * (2 : ℝ))) := by
    intro x hx y hy
    rw [AddCircle.coR hx.1 hy.1]
    change σ (b8j x) = σ (b8j y) ↔ _
    rw [abD _ (jU hx) _ (jU hy)]
    simp only [aco2,Prod.mk.injEq,show 4 * (2 : ℝ) = 8 by norm_num]
    constructor
    · rintro (⟨hs,ht⟩ | ⟨hs,hs',ht⟩ | ⟨hs,hs',ht⟩)
      · exact ⟨by linarith,Or.inl hs⟩
      · exact ⟨by linarith,Or.inr (Or.inl ⟨hs,hs'⟩)⟩
      · exact ⟨by linarith,Or.inr (Or.inr ⟨hs',hs⟩)⟩
    · rintro ⟨ht,hs | ⟨hs,hs'⟩ | ⟨hs,hs'⟩⟩
      · exact Or.inl ⟨hs,by rw [ht]⟩
      · exact Or.inr (Or.inl ⟨hs,hs',by rw [ht]⟩)
      · exact Or.inr (Or.inr ⟨hs',hs,by rw [ht]⟩)
  obtain ⟨g,hg,hgi,ax9,p8,ao2⟩ := aco6
    lV (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num : 4 * (1 / 8 : ℝ) < 2)
    (σ ∘ b8j) hφ iNh
  have rzv (v : ℝ) : b8j '' (Icc (0 : ℝ) (4 * 2) ×ˢ {v}) =
      Icc (0 : ℝ) 8 ×ˢ {4 * v + 1 / 2} := by
    ext z
    constructor
    · rintro ⟨⟨s,u⟩,⟨hs,hu⟩,rfl⟩
      change u = v at hu
      subst u
      change s ∈ Icc 0 8 ∧ 4 * v + 1 / 2 ∈ ({4 * v + 1 / 2} : Set ℝ)
      exact ⟨by convert hs using 1; norm_num,rfl⟩
    · rintro ⟨hs,hu⟩
      exact ⟨(z.1,v),⟨by convert hs using 1; norm_num,rfl⟩,Prod.ext rfl hu.symm⟩
  have lW (v : ℝ) (hv : v ∈ Icc (-(1 / 8 : ℝ)) (1 / 8)) :
      frontier (_root_.dO.aeD 2 v) = {x ∈ Ann | depth 2 x = v} := by
    ext x
    rw [_root_.dO.bey,mem_ofPred_eq]
    exact ⟨fun hx => ⟨arO.mpr (hx.symm ▸ hv),hx⟩,And.right⟩
  refine ⟨g,hg,hgi,?_,?_,?_,?_⟩
  · rw [ax9,image_comp,aco5,himage]
  · intro i s hs u
    have hs8 : s ∈ Icc 0 (4 * (2 : ℝ)) := by
      have hi7 : (i.val : ℝ) ≤ 7 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
      exact ⟨(Nat.cast_nonneg i.val).trans hs.1,by linarith [hs.2]⟩
    rw [p8 s hs8 u]
    exact hvalue i _ ⟨hs,(jU (show (s,(u : ℝ)) ∈ rectangle (4 * (2 : ℝ)) (1 / 8)
      from ⟨hs8,u.property⟩)).2⟩
  · rw [lW _ (by norm_num),ao2 _ (by norm_num),image_comp,rzv]
    norm_num
    exact rzw f σ hvalue (by norm_num : (0 : ℝ) ∈ I)
  · rw [lW _ (by norm_num),ao2 _ (by norm_num),image_comp,rzv]
    norm_num
    exact rzw f σ hvalue (by norm_num : (1 : ℝ) ∈ I)
end PoincareMT.aY.dO.Annuli.cFi
end
section
open Set Geometry
namespace PoincareMT.aY.dO.Annuli
open aef
local notation "P2" => (ℝ × ℝ)
theorem ryg
    {S T : Set P2}
    (hS : c8 P2 S (frontier S))
    (hT : c8 P2 T (frontier T)) (hST : S ⊆ interior T)
    (c : P2 → P2) (hc : fF c source) (hci : InjOn c source)
    (hin : MapsTo c source (T \ interior S))
    (o9 : ∀ p ∈ source, c p ∈ frontier T ↔ p.1 = 0)
    (hinner : ∀ p ∈ source, c p ∈ frontier S ↔ p.1 = 1) :
    ∃ E : Set P2, c8 P2 E (frontier E) ∧
      E ∪ c '' source = T \ interior S ∧
      E ∩ (c '' source) = c '' (arm (-1) ∪ arm 1) ∧
      E ⊆ T \ interior S ∧
      frontier E = (E ∩ (frontier T ∪ frontier S)) ∪ c '' (arm (-1) ∪ arm 1) := by
  have hsub (t : ℝ) (ht : t = 0 ∨ t = 1) : dvC t ⊆ source :=
    ndZ (by rcases ht with rfl|rfl <;> norm_num)
  have hball : c8 P2 (c '' source) (c '' frontier source) :=
    acl6.image hc hci
  have cW : frontier (c '' source) = c '' frontier source :=
    hball.aGR rfl
  have hD : c8 P2 (c '' source) (frontier (c '' source)) :=
    cW ▸ hball
  have j6 (t : ℝ) (ht : t = 0 ∨ t = 1) :
      c8 ℝ (c '' dvC t) {c (t,-1),c (t,1)} := by
    simpa only [image_pair] using (ryd t).aqT hc (hsub t ht) hci
  have hne (t : ℝ) (ht : t = 0 ∨ t = 1) : c (t,-1) ≠ c (t,1) := by
    intro heq
    have heq' := hci (x₁ := (t,-1)) (x₂ := (t,1))
      (hsub t ht ⟨rfl,by norm_num⟩) (hsub t ht ⟨rfl,by norm_num⟩) heq
    have := congrArg Prod.snd heq'
    norm_num at this
  have hDS : S ∩ c '' source = c '' dvC 1 := by
    ext x
    constructor
    · rintro ⟨hx,⟨p,hp,rfl⟩⟩
      exact ⟨p,⟨(hinner p hp).mp ⟨subset_closure hx,(hin hp).2⟩,hp.2⟩,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      have hpS := hsub 1 (Or.inr rfl) hp
      exact ⟨hS.1 ((hinner p hpS).mpr hp.1),⟨p,hpS,rfl⟩⟩
  have hDU : (c '' source) ∩ frontier T = c '' dvC 0 := by
    ext x
    constructor
    · rintro ⟨⟨p,hp,rfl⟩,hx⟩
      exact ⟨p,⟨(o9 p hp).mp hx,hp.2⟩,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      have hpS := hsub 0 (Or.inl rfl) hp
      exact ⟨⟨p,hpS,rfl⟩,(o9 p hpS).mpr hp.1⟩
  obtain ⟨E,hE,hcover,nZ,jyc,gOT⟩ := acl7 hS hT hD
    hST (fun _ hx => (hin.image_subset hx).1) (j6 0 (Or.inl rfl))
    (j6 1 (Or.inr rfl)) (hne 0 (Or.inl rfl)) (hne 1 (Or.inr rfl)) hDS
    (by rintro x ⟨p,hp,rfl⟩; exact (hinner p (hsub 1 (Or.inr rfl) hp)).mpr hp.1)
    (by rw [cW]; exact image_mono (acl8 (Or.inr rfl))) hDU
  suffices kS : E ∩ (c '' source) = c '' (arm (-1) ∪ arm 1) by
    exact ⟨E,hE,hcover,kS,jyc,kS ▸ gOT⟩
  rw [nZ,cW]
  have hpoint {p : P2} (hp : p ∈ source) (t : ℝ) (ht : t = 0 ∨ t = 1) :
      c p ∈ ({c (t,-1),c (t,1)} : Set P2) ↔ p = (t,-1) ∨ p = (t,1) := by
    constructor
    · rintro (h|h)
      · exact Or.inl (hci hp (hsub t ht ⟨rfl,by norm_num⟩) h)
      · exact Or.inr (hci hp (hsub t ht ⟨rfl,by norm_num⟩) h)
    · rintro (rfl|rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
  ext x
  constructor
  · rintro ⟨⟨p,hp,rfl⟩,kO⟩
    obtain ⟨hpS,bMe⟩ := (nd0 p).mp hp
    refine ⟨p,?_,rfl⟩
    have kH : p.2 = -1 ∨ p.2 = 1 := by
      rcases bMe with ht|ht|hu|hu
      · have hpE : p ∈ dvC 0 := ⟨ht,hpS.2⟩
        have cQU : c p ∈ ({c (0,-1),c (0,1)} : Set P2) :=
          by_contra fun hn => kO (Or.inr ⟨⟨p,hpE,rfl⟩,hn⟩)
        rcases (hpoint hpS 0 (Or.inl rfl)).mp cQU with h|h
        · exact Or.inl (congrArg Prod.snd h)
        · exact Or.inr (congrArg Prod.snd h)
      · have hpE : p ∈ dvC 1 := ⟨ht,hpS.2⟩
        have cQU : c p ∈ ({c (1,-1),c (1,1)} : Set P2) :=
          by_contra fun hn => kO (Or.inl ⟨⟨p,hpE,rfl⟩,hn⟩)
        rcases (hpoint hpS 1 (Or.inr rfl)).mp cQU with h|h
        · exact Or.inl (congrArg Prod.snd h)
        · exact Or.inr (congrArg Prod.snd h)
      · exact Or.inl hu
      · exact Or.inr hu
    exact kH.elim (fun h => Or.inl ⟨hpS.1,h⟩) (fun h => Or.inr ⟨hpS.1,h⟩)
  · rintro ⟨p,hp,rfl⟩
    have hpS : p ∈ source := by
      rcases hp with h|h <;> exact ⟨h.1,by rw [show p.2 = _ from h.2]; norm_num⟩
    have kH : p.2 = -1 ∨ p.2 = 1 := hp.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2)
    refine ⟨⟨p,(nd0 p).mpr ⟨hpS,Or.inr (Or.inr kH)⟩,rfl⟩,?_⟩
    rintro (⟨⟨q,hq,hqp⟩,hn⟩|⟨⟨q,hq,hqp⟩,hn⟩)
    · have heq := hci (hsub 1 (Or.inr rfl) hq) hpS hqp
      have ht : p.1 = 1 := heq ▸ hq.1
      apply hn
      exact (hpoint hpS 1 (Or.inr rfl)).mpr
        (kH.elim (fun h => Or.inl (Prod.ext ht h)) (fun h => Or.inr (Prod.ext ht h)))
    · have heq := hci (hsub 0 (Or.inl rfl) hq) hpS hqp
      have ht : p.1 = 0 := heq ▸ hq.1
      apply hn
      exact (hpoint hpS 0 (Or.inl rfl)).mpr
        (kH.elim (fun h => Or.inl (Prod.ext ht h)) (fun h => Or.inr (Prod.ext ht h)))
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "Ann" => m9 8 1
local notation "p0" => (4 * (8 : ℝ))
local notation "Circle" => AddCircle p0
local notation "Rect" => rectangle p0 1
local notation "I" => unitInterval
theorem acff
    (H : I → Rect ≃ₜ Rect)
    (F Fi : (ℝ × P2) → P2)
    (hF : fF F (Icc (0 : ℝ) 1 ×ˢ Rect))
    (hFi : fF Fi (Icc (0 : ℝ) 1 ×ˢ Rect))
    (aos : ∀ t : I, ∀ x : Rect, F (t, x) = (H t x : P2))
    (rvH : ∀ t : I, ∀ x : Rect, Fi (t, x) = ((H t).symm x : P2))
    (hfix : ∀ t : I, ∀ x : Rect,
      (x : P2).1 = 0 ∨ (x : P2).1 = p0 ∨ (x : P2).2 = -1 ∨ (x : P2).2 = 1 → H t x = x) :
    ∃ (A : I → Ann ≃ₜ Ann) (g gi : (ℝ × P2) → P2),
      fF g (Icc (0 : ℝ) 1 ×ˢ Ann) ∧
      fF gi (Icc (0 : ℝ) 1 ×ˢ Ann) ∧
      (∀ t : I, ∀ x : Ann, g (t, x) = (A t x : P2)) ∧
      (∀ t : I, ∀ x : Ann, gi (t, x) = ((A t).symm x : P2)) ∧
      Qf (fun p : I × Ann => A p.1 p.2) ∧
      Qf (fun p : I × Ann => (A p.1).symm p.2) ∧
      (∀ (t : I) (side : Bool) z, A t (ab3 side z) = ab3 side z) ∧
      ∀ (t : I) (s : ℝ) (hs : s ∈ Icc 0 p0) (u : Icc (-1 : ℝ) 1),
        (A t ⟨aen 8 (by norm_num) ((s : Circle), u),
          _root_.dO.ax1 (by norm_num) (by norm_num) _ u⟩ : P2) =
        aen 8 (by norm_num)
          (((H t ⟨(s, u), hs, u.property⟩ : P2).1 : Circle),
            (H t ⟨(s, u), hs, u.property⟩ : P2).2) := by
  classical
  let : Fact (0 < p0) := ⟨by norm_num⟩
  have afm : ∃ K : SimplicialComplex ℝ P2, K.faces.Finite ∧ K.space = Rect := by
    obtain ⟨c, ⟨f, hf, _⟩, _⟩ := gai
      (L := p0) (d := 1) (by norm_num) (by norm_num) (0 : Fin 4)
    obtain ⟨K, hK, hKs, _⟩ := hf
    exact ⟨K, hK, hKs⟩
  obtain ⟨K, hK, hKs⟩ := afm
  have hHt (t : I) : (H t).f8 := by
    let j : P2 →ᴬ[ℝ] ℝ × P2 :=
      (ContinuousAffineMap.const ℝ P2 (t : ℝ)).prod (ContinuousAffineMap.id ℝ P2)
    have hj : fF j Rect := by
      rw [← hKs]
      exact (K.wY j).afb hK
    exact ⟨fun x => F (t, x), hF.comp hj (fun x hx => ⟨t.property, hx⟩),
      fun x => (aos t x).symm⟩
  have hA (t : I) := q4B
    (L := 8) (d := 1) (by norm_num) (by norm_num) (H t) (hHt t)
    (fun u => congrArg Subtype.val (hfix t _ (Or.inl rfl)))
    (fun u => congrArg Subtype.val (hfix t _ (Or.inr (Or.inl rfl))))
  choose A b23 p8 using hA
  let g : (ℝ × P2) → P2 := fun p =>
    if ht : p.1 ∈ Icc (0 : ℝ) 1 then
      if hx : p.2 ∈ Ann then A ⟨p.1, ht⟩ ⟨p.2, hx⟩ else 0
    else 0
  let gi : (ℝ × P2) → P2 := fun p =>
    if ht : p.1 ∈ Icc (0 : ℝ) 1 then
      if hx : p.2 ∈ Ann then (A ⟨p.1, ht⟩).symm ⟨p.2, hx⟩ else 0
    else 0
  have ag6 (t : I) (x : Ann) : g (t, x) = (A t x : P2) := by
    simp only [g, dif_pos t.property, dif_pos x.property]
  have ncP (t : I) (x : Ann) : gi (t, x) = ((A t).symm x : P2) := by
    simp only [gi, dif_pos t.property, dif_pos x.property]
  let Q : P2 → P2 := fun x => aen 8 (by norm_num) ((x.1 : Circle), x.2)
  have hQ : fF Q Rect := by
    simpa only [Q, rectangle, zero_add] using iSw
      (L := 8) (d := 1) (c := 0) (by norm_num) (by norm_num) (by norm_num)
      (AddCircle.coe_zero _)
  have acfg : MapsTo F (Icc (0 : ℝ) 1 ×ˢ Rect) Rect := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    rw [aos ⟨t, ht⟩ ⟨x, hx⟩]
    exact (H ⟨t, ht⟩ ⟨x, hx⟩).property
  have acfh : MapsTo Fi (Icc (0 : ℝ) 1 ×ˢ Rect) Rect := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    rw [rvH ⟨t, ht⟩ ⟨x, hx⟩]
    exact ((H ⟨t, ht⟩).symm ⟨x, hx⟩).property
  have hg : fF g (Icc (0 : ℝ) 1 ×ˢ Ann) := by
    apply rvI (by norm_num) (by norm_num)
      (Q ∘ F) g (hQ.comp hF acfg)
    intro t ht s hs u
    rw [ag6 ⟨t, ht⟩ ⟨_, _root_.dO.ax1
      (by norm_num) (by norm_num) _ u⟩, p8 ⟨t, ht⟩ s hs u, Function.comp_apply,
      aos ⟨t, ht⟩ ⟨(s, u), hs, u.property⟩]
  have acfi (t : I) (s : ℝ) (hs : s ∈ Icc 0 p0) (u : Icc (-1 : ℝ) 1) :
      ((A t).symm ⟨Q (s, u), _root_.dO.ax1
        (by norm_num) (by norm_num) _ u⟩ : P2) =
      Q ((H t).symm ⟨(s, u), hs, u.property⟩) := by
    let y : Rect := (H t).symm ⟨(s, u), hs, u.property⟩
    have hy : Q y ∈ Ann := _root_.dO.ax1
      (by norm_num) (by norm_num) _ ⟨(y : P2).2, y.property.2⟩
    have hv : A t ⟨Q y, hy⟩ = ⟨Q (s, u), _root_.dO.ax1
        (by norm_num) (by norm_num) _ u⟩ := by
      apply Subtype.ext
      rw [p8 t (y : P2).1 y.property.1 ⟨(y : P2).2, y.property.2⟩]
      change Q (H t y) = Q (s, u)
      rw [(H t).apply_symm_apply]
    exact congrArg Subtype.val ((A t).symm_apply_eq.mpr hv.symm)
  have hgi : fF gi (Icc (0 : ℝ) 1 ×ˢ Ann) := by
    apply rvI (by norm_num) (by norm_num)
      (Q ∘ Fi) gi (hQ.comp hFi acfh)
    intro t ht s hs u
    rw [ncP ⟨t, ht⟩ ⟨_, _root_.dO.ax1
      (by norm_num) (by norm_num) _ u⟩, acfi ⟨t, ht⟩ s hs u, Function.comp_apply,
      rvH ⟨t, ht⟩ ⟨(s, u), hs, u.property⟩]
  have hcg : Qf (fun p : I × Ann => g ((p.1 : ℝ), (p.2 : P2))) :=
    hg.continuousOn.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)) (fun p => ⟨p.1.property, p.2.property⟩)
  have hcgi : Qf (fun p : I × Ann => gi ((p.1 : ℝ), (p.2 : P2))) :=
    hgi.continuousOn.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)) (fun p => ⟨p.1.property, p.2.property⟩)
  refine ⟨A, g, gi, hg, hgi, ag6, ncP,
    continuous_induced_rng.mpr (hcg.congr (fun p => ag6 p.1 p.2)),
    continuous_induced_rng.mpr (hcgi.congr (fun p => ncP p.1 p.2)), ?_, p8⟩
  intro t side z
  let s : ℝ := AddCircle.equivIco p0 0 z
  have hs : s ∈ Icc 0 p0 := ⟨(AddCircle.equivIco _ _ z).property.1,
    by simpa using (AddCircle.equivIco p0 0 z).property.2.le⟩
  have hz : (s : Circle) = z := AddCircle.coe_equivIco
  cases side
  · have hh := p8 t s hs ⟨-1, by norm_num⟩
    rw [hfix t _ (Or.inr (Or.inr (Or.inl rfl)))] at hh
    apply Subtype.ext
    simpa only [ab3, Bool.false_eq_true, ↓reduceIte, ← hz] using hh
  · have hh := p8 t s hs ⟨1, by norm_num⟩
    rw [hfix t _ (Or.inr (Or.inr (Or.inr rfl)))] at hh
    apply Subtype.ext
    simpa only [ab3, ↓reduceIte, ← hz] using hh
end PoincareMT.aY.dO
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
local notation "V" => (V2 × ℝ)
variable {E : Type*} [Qb E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
  {R D : Set E} {b : closedBall (0 : V2) 1 ≃ₜ D}
theorem aqk.iWC
    (T : aqk R D b) {c : E ≃ᴬ[ℝ] V}
    (C : cdk T c) (p : T.disk.vertices)
    (ah0 : (p : E) ∈ frontier R) :
    ∃ a : Bool → E, a false ≠ a true ∧
      c8 ℝ (T.aV1 p ∩ frontier R) {a false, a true} ∧
      ContinuousOn (C.labels.height p) ((T.aiQ p).space ∩ frontier R) ∧
      ((T.aiQ p).space ∩ frontier R) ∩ {x | C.labels.height p x = 0} =
        T.aV1 p ∩ frontier R ∧
      (((T.aiQ p).space ∩ frontier R) ∩ ((T.aiQ p).link p).space) ∩
          {x | C.labels.height p x = 0} = {a false, a true} := by
  obtain ⟨u, v, huv, hA, _, hinter⟩ :=
    T.iWD p ah0
  let a : Bool → E := fun j => if j then v else u
  let F := (T.aiQ p).space ∩ frontier R
  let Q := F ∩ ((T.aiQ p).link p).space
  let A := T.aV1 p ∩ frontier R
  have hsource : (T.aiQ p).space ⊆ (T.aB3 p).chart.source :=
    (T.dhH p).2.2.2.1
  have bYx : IsClosed R := T.dZX ▸
    (T.region.adC (T.finite.subset T.gWV)).isClosed
  have hzero (x : E) (hx : x ∈ F) : C.labels.height p x = 0 ↔ x ∈ D :=
    C.labels.height_eq_zero_iff p (hsource hx.1) (bYx.frontier_subset hx.2)
  have a5e : F ∩ {x | C.labels.height p x = 0} = A := by
    ext x
    constructor
    · intro hx
      exact ⟨(T.eEd p).symm.subset
        ⟨hx.1.1, (hzero x hx.1).mp hx.2⟩, hx.1.2⟩
    · intro hx
      have hxB := (T.eEd p).subset hx.1
      exact ⟨⟨hxB.1, hx.2⟩, (hzero x ⟨hxB.1, hx.2⟩).mpr hxB.2⟩
  have hAF : A ⊆ F := by
    intro x hx
    exact ⟨((T.eEd p).subset hx.1).1, hx.2⟩
  have hAQ : A ∩ Q = {u, v} := by
    rw [← hinter]
    ext x
    constructor
    · intro hx
      exact ⟨hx.1, hx.1.1, hx.2.2⟩
    · intro hx
      exact ⟨hx.1, hAF hx.1, hx.2.2⟩
  have hQzero : Q ∩ {x | C.labels.height p x = 0} = {u, v} := by
    rw [← hAQ]
    ext x
    constructor
    · exact fun hx => ⟨a5e.subset ⟨hx.1.1, hx.2⟩, hx.1⟩
    · exact fun hx => ⟨hx.2, (a5e.symm.subset hx.1).2⟩
  refine ⟨a, huv, hA, (C.labels.erF p).mono
    (inter_subset_left.trans hsource), a5e, hQzero⟩
end PoincareMT.aY.afP
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem abE6 {E : Type*}
    [Qb E] [Qc ℝ E] [FiniteDimensional ℝ E]
    {R D : Set E} (a : E ≃ᴬ[ℝ] V3)
    (abE7 : j3
      (fun _ : Unit => (Homeomorph.refl V3).toOpenPartialHomeomorph) (a '' R))
    (hDR : D ⊆ R)
    (b : closedBall (0 : V2) 1 ≃ₜ D) (hb : b.f8)
    (kZ : ∀ x : closedBall (0 : V2) 1,
      (b x : E) ∈ frontier R ↔ (x : V2) ∈ sphere (0 : V2) 1)
    {p : E} (hpD : p ∈ D) :
    ∃ C : kne R D, p ∈ C.chart.source := by
  classical
  have himage (S : Set E) (x : E) : a x ∈ a '' S ↔ x ∈ S := by
    constructor
    · rintro ⟨y, hy, heq⟩
      exact a.injective heq ▸ hy
    · exact mem_image_of_mem a
  have cW : a '' frontier R = frontier (a '' R) :=
    a.toHomeomorph.image_frontier R
  let bA : closedBall (0 : V2) 1 ≃ₜ (a '' D) := b.trans (a.toHomeomorph.image D)
  have hbA : bA.f8 := by
    obtain ⟨f, hf, hbf⟩ := hb
    exact ⟨fun x => a (f x), hf.postcomp a.toContinuousAffineMap,
      fun x => congrArg a (hbf x)⟩
  have dH9 (x : closedBall (0 : V2) 1) :
      (bA x : V3) ∈ frontier (a '' R) ↔ (x : V2) ∈ sphere (0 : V2) 1 := by
    change a (b x : E) ∈ frontier (a '' R) ↔ _
    rw [← cW, himage]
    exact kZ x
  have hpA : a p ∈ a '' D := mem_image_of_mem a hpD
  obtain ⟨C, hpC⟩ : ∃ C : kne (a '' R) (a '' D),
      a p ∈ C.chart.source := by
    by_cases ah0 : p ∈ frontier R
    · have abE8 : a p ∈ frontier (a '' R) :=
        cW.subset (mem_image_of_mem a ah0)
      obtain ⟨H, hpH, _, hH, hHi, _, hHR, hHD⟩ :=
        abE9 abE7 (image_mono hDR)
          bA hbA dH9 hpA abE8
      exact ⟨⟨H, hH, hHi, Or.inr ⟨hHR, hHD⟩⟩, hpH⟩
    · have aMk : p ∈ interior R := by
        by_contra hn
        exact ah0 ⟨subset_closure (hDR hpD), hn⟩
      have abFa : a p ∈ interior (a '' R) := by
        change a.toHomeomorph p ∈ interior (a.toHomeomorph '' R)
        rw [← a.toHomeomorph.image_interior]
        exact mem_image_of_mem a aMk
      obtain ⟨H, hpH, hHR, _, hH, hHi, _, hHD⟩ :=
        qOi (by simp) bA hbA dH9 hpA abFa
      exact ⟨⟨H, hH, hHi, Or.inl ⟨hHR, hHD⟩⟩, hpH⟩
  let H := a.toHomeomorph.toOpenPartialHomeomorph.trans C.chart
  have hH : k7 H H.source :=
    C.afd.comp
      (adV a.toContinuousAffineMap isOpen_univ)
  have hHi : k7 H.symm H.target :=
    (adV a.symm.toContinuousAffineMap isOpen_univ).comp
      C.abFb
  have oq :
      (H.source ⊆ interior R ∧ ∀ x ∈ H.source, x ∈ D ↔ (H x).2 = 0) ∨
      ((∀ x ∈ H.source, x ∈ R ↔ 0 ≤ (H x).1.1) ∧
        ∀ x ∈ H.source, x ∈ D ↔ 0 ≤ (H x).1.1 ∧ (H x).2 = 0) := by
    rcases C.model with ⟨hsource, adH⟩ | ⟨wD, aj9⟩
    · left
      constructor
      · intro x hx
        have hax := hsource hx.2
        change a.toHomeomorph x ∈ interior (a.toHomeomorph '' R) at hax
        rw [← a.toHomeomorph.image_interior] at hax
        exact (himage (interior R) x).mp hax
      · intro x hx
        exact (himage D x).symm.trans (adH (a x) hx.2)
    · right
      exact ⟨fun x hx => (himage R x).symm.trans (wD (a x) hx.2),
        fun x hx => (himage D x).symm.trans (aj9 (a x) hx.2)⟩
  exact ⟨⟨H, hH, hHi, oq⟩, ⟨mem_univ p, hpC⟩⟩
end PoincareMT.aY.afP
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
local notation "Cube" => closedBall (0 : V2) 1
variable {E : Type*} [Qb E] [Qc ℝ E]
  [DecidableEq E] {R D : Set E} {b : Cube ≃ₜ D}
theorem aqk.kng
    (T : aqk R D b) (s : Finset E) :
    let : Fintype T.disk.faces := (T.finite.subset T.aQa).fintype
    T.apH s = (T.disk.m6 s).space := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let : Fintype T.disk.faces := (T.finite.subset T.aQa).fintype
  have hND : (T.ambient.m6 s).space ∩ D =
      (T.disk.m6 s).space := by
    simpa only [T.beI] using
      T.ambient.aQO T.disk T.aQa s
  ext x
  constructor
  · exact fun hx => hND.subset ⟨hx.1.1, hx.2⟩
  · intro hx
    obtain ⟨hxN, hxD⟩ := hND.symm.subset hx
    exact ⟨⟨hxN, T.dZW hxD⟩, hxD⟩
theorem aqk.eiS
    (T : aqk R D b) {s t : Finset E}
    (hs : s ∈ T.disk.faces) (_ht : t ∈ T.disk.faces) (hst : s ⊂ t) :
    T.ad3 t ⊆ T.ak6 s := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let N := T.ambient.m6 s
  let M := T.ambient.m6 t
  have hMN : M ≤ N := T.ambient.a04 hst.subset
  have hML : M ≤ N.link (s.centroid ℝ id) := by
    intro a ha
    have haN := hMN ha
    have dDE : a ∈ (N.jZ (s.centroid ℝ id)).faces :=
      (T.ambient.bpt (T.aQa hs)).symm ▸ haN
    refine ⟨haN, ?_, dDE.2⟩
    intro hcs
    obtain ⟨u, hu, htu, he⟩ := ha.2 _ hcs
    have heq : (⟨u, hu⟩ : T.ambient.faces) = ⟨s, T.aQa hs⟩ :=
      T.ambient.aGt he
    have hus : u = s := congrArg Subtype.val heq
    exact hst.not_subset (hus ▸ htu)
  intro x hx
  exact Or.inl ⟨SimplicialComplex.zV hML hx.1, hx.2⟩
theorem aqk.duU
    (T : aqk R D b) (s t : Finset E) :
    T.ad3 s ∩ T.ad3 t = T.ad3 (s ∪ t) := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  have h := T.ambient.bYL s t
  ext x
  constructor
  · exact fun hx => ⟨h.subset ⟨hx.1.1, hx.2.1⟩, hx.1.2⟩
  · intro hx
    have hxt := h.symm.subset hx.1
    exact ⟨⟨hxt.1, hx.2⟩, hxt.2, hx.2⟩
theorem aqk.gbY
    (T : aqk R D b) {s : Finset E}
    (hne : s.Nonempty) (am4 : (s : Set E) ⊆ T.disk.vertices) (hs : s ∉ T.disk.faces) :
    T.ad3 s = ∅ := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  have hsA : s ∉ T.ambient.faces := fun h => hs (T.rhS s h (fun v hv => am4 hv))
  have he := T.ambient.bh1 hne hsA
  change (T.ambient.m6 s).space ∩ R = ∅
  rw [he, empty_inter]
variable [FiniteDimensional ℝ E]
theorem aqk.duR
    (T : aqk R D b) {s : Finset E}
    (hs : s ∈ T.disk.faces) (hcard : s.card = 3) :
    T.apH s = {s.centroid ℝ id} := by
  classical
  let : Fintype T.disk.faces := (T.finite.subset T.aQa).fintype
  rw [T.kng]
  apply Subset.antisymm
  · intro x hx
    obtain ⟨a, ha, hxa⟩ := SimplicialComplex.mem_space_iff.mp hx
    have am4 : (a : Set E) ⊆ {s.centroid ℝ id} := by
      intro y hy
      obtain ⟨u, hu, hsu, huy⟩ := ha.2 y hy
      have hus : u = s := (Finset.eq_of_subset_of_card_le hsu
        (by rw [hcard]; exact T.cE2 hu)).symm
      exact huy.symm.trans (congrArg (fun v : Finset E => v.centroid ℝ id) hus)
    simpa only [convexHull_singleton] using convexHull_mono am4 hxa
  · rintro x rfl
    exact (T.disk.m6 s).vertices_subset_space
      (T.disk.blJ hs)
theorem aqk.duT
    (T : aqk R D b)
    (kZ : ∀ x : Cube, (b x : E) ∈ frontier R ↔ (x : V2) ∈ sphere 0 1)
    {s : Finset E} (hs : s ∈ T.disk.faces) (hcard : s.card = 2)
    (hsF : s ∈ T.boundary.faces) :
    T.apH s ∩ frontier R = {s.centroid ℝ id} := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let : Fintype T.disk.faces := (T.finite.subset T.aQa).fintype
  let : Fintype T.boundary.faces := (T.finite.subset T.boundary_le).fintype
  let N := T.ambient.m6 s
  let L := T.disk.m6 s
  let F := T.boundary.m6 s
  have agh : ∀ u ∈ T.disk.faces, u ∈ T.boundary.faces → s ⊆ u → u = s := by
    intro u hu huf hsu
    by_contra hus
    have hlt := Finset.card_lt_card (hsu.ssubset_of_ne (Ne.symm hus))
    have hbound := T.cE2 hu
    exact T.ei5 kZ hu (by omega) huf
  have kS : L.space ∩ F.space = {s.centroid ℝ id} :=
    T.ambient.mP1
      T.disk T.boundary T.aQa T.boundary_le hs hsF agh
  have hLN : L.space ⊆ N.space := SimplicialComplex.zV
    (T.ambient.bG0 T.disk T.aQa s)
  have hNF : N.space ∩ frontier R = F.space := by
    simpa only [T.bh4] using
      T.ambient.aQO T.boundary T.boundary_le s
  rw [T.kng]
  change L.space ∩ frontier R = _
  calc
    L.space ∩ frontier R = L.space ∩ (N.space ∩ frontier R) := by
      rw [← inter_assoc, inter_eq_left.mpr hLN]
    _ = {s.centroid ℝ id} := by rw [hNF, kS]
end PoincareMT.aY.afP
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
local notation "V" => (V2 × ℝ)
local notation "I" => Icc (-1 : ℝ) 1
variable {E : Type*} [Qb E] [Qc ℝ E]
  [DecidableEq E] {R D : Set E} {b : closedBall (0 : V2) 1 ≃ₜ D}
  {T : aqk R D b} {c : E ≃ᴬ[ℝ] V}
  {C : cdk T c}
structure knk
    (P : dZV T C) (p : T.disk.vertices) where
  map : E × ℝ → E
  afd : fF map
    ((T.ak6 {(p : E)} ∩ D) ×ˢ I)
  injective : InjOn map ((T.ak6 {(p : E)} ∩ D) ×ˢ I)
  inside : MapsTo map ((T.ak6 {(p : E)} ∩ D) ×ˢ I)
    (T.ak6 {(p : E)})
  central : ∀ x ∈ T.ak6 {(p : E)} ∩ D, map (x, 0) = x
  positive : ∀ x ∈ (T.ak6 {(p : E)} ∩ D) ×ˢ I,
    0 ≤ C.labels.height p (map x) ↔ 0 ≤ x.2
  negative : ∀ x ∈ (T.ak6 {(p : E)} ∩ D) ×ˢ I,
    C.labels.height p (map x) ≤ 0 ↔ x.2 ≤ 0
  proper : ∀ x ∈ (T.ak6 {(p : E)} ∩ D) ×ˢ I,
    map x ∈ frontier R ↔ x.1 ∈ frontier R
  fwX : ∀ s ∈ T.disk.faces, 2 ≤ s.card → (p : E) ∈ s →
    ∀ x ∈ T.apH s ×ˢ I, map x = P.map s x
  fwY : (T.aiQ p).space ∩ frontier R ⊆
    map '' ((T.ak6 {(p : E)} ∩ D) ×ˢ I)
end PoincareMT.aY.afP
end
section
open Set Geometry alF
namespace PoincareMT.aY.a3B
variable {E V : Type*} [Qb E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qb V] [Qc ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ}
theorem abEX
    (P : Polygon V (n + 3)) (t : Fin (n + 3) → ℝ)
    (ht : ∀ i, t i ∈ Icc (0 : ℝ) 1) {r eta : ℝ} (hr : 0 < r) (jh : 0 < eta)
    (F : Fin (n + 3) → ((ℝ × ℝ) × ℝ) → V)
    (f : Fin (n + 3) → ((ℝ × ℝ) × ℝ) ≃ᴬ[ℝ] V)
    (hF : ∀ i, fF (F i) (box r))
    (awv : ∀ i, InjOn (F i) (box r))
    (lP : ∀ i, F i '' (({0} ×ˢ Icc (-r) r) ×ˢ {0}) = P.aT2 t i)
    (ahi : ∀ i (j : Bool) u z, u ∈ Icc (-r) r → z ∈ Icc (-r) r →
      F i ((u, if j then r else -r), z) =
        f (if j then finRotate (n + 3) i else i) ((u, 0), z))
    (kS : ∀ i, (F i '' box r) ∩ (F (finRotate (n + 3) i) '' box r) =
      f (finRotate (n + 3) i) '' ((Icc (-r) r ×ˢ {0}) ×ˢ Icc (-r) r))
    (hdisjoint : ∀ i j, i ≠ j → finRotate (n + 3) i ≠ j → finRotate (n + 3) j ≠ i →
      Disjoint (F i '' box r) (F j '' box r))
    {S : Set V} (hS : Qe S) (A : V → ℝ) (c : ℝ) (hA : ContinuousOn A S)
    (adi : S ∩ {x | A x = c} = P.boundary ℝ)
    (ju : ∀ i x, x ∈ box r → A (F i x) = c + x.1.1)
    (adH : ∀ i x, x ∈ box r → (F i x ∈ S ↔ x.2 = 0)) :
    ∃ tau : ℝ, tau ∈ Ioo 0 eta ∧
      ∃ G : (P.boundary ℝ ×ˢ (Icc (-r) r ×ˢ Icc (-r) r) :
          Set (V × (ℝ × ℝ))) ≃ₜ (⋃ i, F i '' box r),
        G.f8 ∧
        (∀ p, A (G p) = c + (p : V × (ℝ × ℝ)).2.1) ∧
        (∀ p, (G p : V) ∈ S ↔ (p : V × (ℝ × ℝ)).2.2 = 0) ∧
        (∀ p : (P.boundary ℝ ×ˢ (Icc (-r) r ×ˢ Icc (-r) r) :
          Set (V × (ℝ × ℝ))), (p : V × (ℝ × ℝ)).2 = 0 →
            (G p : V) = (p : V × (ℝ × ℝ)).1) ∧
        S ∩ {x | |A x - c| ≤ tau} ⊆ ⋃ i, F i '' box r := by
  obtain ⟨G, hG, gWU⟩ := P.abEY t ht F
    (fun i => f i) hr hF awv lP ahi kS hdisjoint
  obtain ⟨bgb, e4h, cUC⟩ :=
    G.abEZ F gWU A c ju adH
  have bV1 := P.abE0 t ht F f
    hr hF awv lP ahi kS
  obtain ⟨tau, kB, sW⟩ := P.abE1
    hS isOpen_interior bV1 A c hA adi jh
  exact ⟨tau, kB, G, hG, bgb, e4h, cUC, sW.trans interior_subset⟩
end PoincareMT.aY.a3B
end
section
open Set Geometry
namespace PoincareMT.aY.a3B
variable {E : Type*} [Qb E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
def bMG {D : Set (E × ℝ)} (e : D ≃ₜ D) (d : Set E) (t : ℝ) :
    Set (E × ℝ) :=
  {z | ∃ p : D, (p : E × ℝ).1 ∈ d ∧ (p : E × ℝ).2 = t ∧ (e p : E × ℝ) = z}
def bHe {F : Type*} [Qb F] [Qc ℝ F]
    (S C d : Set F) (A : F → ℝ) (c : ℝ) : Prop :=
  ∃ B : Set F,
    c8 ((ℝ × ℝ) × ℝ) B (d ∪ (S ∩ {x | A x ≤ c})) ∧
    B ⊆ interior C ∧ B ⊆ {x | A x ≤ c} ∧
    c8 ((ℝ × ℝ) × ℝ)
      (frontier (C ×ˢ Icc (-1 : ℝ) 1) \ interior B ×ˢ {1})
      ((d ∪ (S ∩ {x | A x ≤ c})) ×ˢ {(1 : ℝ)})
theorem abEg
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hcv : Convex ℝ K.space)
    {r : ℝ} (hr : 0 < r)
    (e : (K.space ×ˢ Icc (-r) r : Set (E × ℝ)) ≃ₜ (K.space ×ˢ Icc (-r) r))
    (he : e.f8)
    (ju : ∀ p, (e p : E × ℝ).2 = (p : E × ℝ).2)
    (hstart : ∀ p : (K.space ×ˢ Icc (-r) r : Set (E × ℝ)),
      (p : E × ℝ).2 = 0 → e p = p)
    {S C : Set (E × ℝ)} {d q : Set E}
    (hd : Qe d) (hdK : d ⊆ interior K.space)
    (hdC : ∀ x ∈ d, (x, (0 : ℝ)) ∈ interior C) (hqd : q ⊆ d)
    (adi : ∀ p, (e p : E × ℝ) ∈ S ↔ (p : E × ℝ).1 ∈ q)
    (sW : S ∩ {p | p.2 ∈ Icc (-r) r} ⊆ K.space ×ˢ Icc (-r) r) :
    ∃ ε : ℝ, 0 < ε ∧ ε < r ∧
      ∀ a b : ℝ, |a| ≤ ε → |b| ≤ ε → a ≤ b →
        bHe S C (bMG e d a) Prod.snd a →
          bHe S C (bMG e d b) Prod.snd b := by
  classical
  let D : Set (E × ℝ) := K.space ×ˢ Icc (-r) r
  have bhY : Qe D := (K.adC hK).prod isCompact_Icc
  have brQ : Convex ℝ D := hcv.prod (convex_Icc (-r) r)
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨J, hJ, hJI, _⟩, _⟩, _⟩ :=
    aa2 (show -r < r by linarith)
  obtain ⟨R, hR, m3j, _⟩ := K.bwJ J hK hJ
  have hRD : R.space = D := by rw [m3j, hJI]
  obtain ⟨H, hHS, _, _, _, _, _, hHe, _⟩ := he.ftn rfl
  let U : Set (E × ℝ) := H.source ∩ H ⁻¹' interior C
  have hU : IsOpen U := H.isOpen_inter_preimage isOpen_interior
  have dPL : U ⊆ interior D := by
    intro p hp
    exact hHS.subset hp.1
  have hbase : d ×ˢ {(0 : ℝ)} ⊆ U := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    have ht0 : t = 0 := mem_singleton_iff.mp ht
    subst t
    have hpD : (x, (0 : ℝ)) ∈ D :=
      ⟨interior_subset (hdK hx), by constructor <;> linarith⟩
    refine ⟨?_, ?_⟩
    · rw [hHS]
      change (x, (0 : ℝ)) ∈ interior (K.space ×ˢ Icc (-r) r)
      rw [interior_prod_eq, interior_Icc]
      exact ⟨hdK hx, by constructor <;> linarith⟩
    · change H (x, (0 : ℝ)) ∈ interior C
      rw [hHe ⟨(x, 0), hpD⟩, hstart ⟨(x, 0), hpD⟩ rfl]
      exact hdC x hx
  obtain ⟨u, v, _, hv, hdu, h0v, huv⟩ :=
    generalized_tube_lemma hd isCompact_singleton hU hbase
  obtain ⟨η, hη, hηv⟩ := Metric.isOpen_iff.mp hv 0 (h0v (mem_singleton 0))
  have aa9 : d ×ˢ Icc (-η / 2) (η / 2) ⊆ U := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    apply huv
    refine ⟨hdu hx, hηv ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    have habs : |t| ≤ η / 2 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
    exact habs.trans_lt (by linarith)
  obtain ⟨g, L, hL, hLU, hg, abEh, b3C, bK4, _, aUM, _⟩ :=
    SimplicialComplex.rhC
      (hd.prod isCompact_Icc) hU aa9
  let σ : E × ℝ → ℝ := fun p => (g p).1
  have hσL : fF σ L.space :=
    hg.postcomp (ContinuousLinearMap.fst ℝ ℝ (E × ℝ)).toContinuousAffineMap
  have knb (p : E × ℝ) (hp : p ∉ L.space) : σ p = 0 := by
    dsimp [σ]
    rw [b3C p hp]
    rfl
  have hσD : fF σ D := by
    rw [← hRD]
    exact hσL.m3k bK4.fst
      (ContinuousAffineMap.const ℝ (E × ℝ) (0 : ℝ)) knb R hR
  let f : E × ℝ → E × ℝ := fun p => (0, σ p)
  have hf : fF f D := by
    have hz : fF (fun _ : E × ℝ => (0 : E)) D := by
      rw [← hRD]
      exact (R.wY
        (ContinuousAffineMap.const ℝ (E × ℝ) (0 : E))).afb hR
    exact hz.prod_mk hσD
  have hfzero (p : E × ℝ) (hp : p ∈ frontier D) : f p = 0 := by
    have hpL : p ∉ L.space := fun h => hp.2 (dPL (hLU h))
    simp only [f, knb p hpL, Prod.mk_zero_zero]
  obtain ⟨ε₀, hε₀, cQ⟩ := hf.rhD brQ hfzero
  let ε := min (r / 2) (min (η / 2) (ε₀ / 4))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεr : ε ≤ r / 2 := min_le_left _ _
  have hεη : ε ≤ η / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have au7 : ε ≤ ε₀ / 4 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε, hε, by linarith, ?_⟩
  intro a b ha hb hab hcap
  let δ := b - a
  have hδ : 0 ≤ δ := sub_nonneg.mpr hab
  have aqC : |δ| ≤ ε₀ := by
    rw [abs_of_nonneg hδ]
    have ha' := (abs_le.mp ha).1
    have hb' := (abs_le.mp hb).2
    dsimp [δ]
    linarith
  have haI : a ∈ Icc (-r) r := by
    obtain ⟨hal, hau⟩ := abs_le.mp ha
    constructor <;> linarith
  have hbI : b ∈ Icc (-r) r := by
    obtain ⟨hbl, hbu⟩ := abs_le.mp hb
    constructor <;> linarith
  obtain ⟨T, hT, bUC, _, tD, htD, gbQ⟩ := cQ δ aqC
  have f4e (p : E × ℝ) : T p = (p.1, p.2 + δ * σ p) := by
    by_cases hp : p ∈ D
    · rw [hT p hp]
      apply Prod.ext
      · change p.1 + δ • (0 : E) = p.1
        simp
      · rfl
    · have hpL : p ∉ L.space := fun h => hp (interior_subset (dPL (hLU h)))
      rw [bUC p (fun hi => hp (interior_subset hi)), knb p hpL]
      simp
  have gWR (p : E × ℝ) : (T p).1 = p.1 := by rw [f4e]
  have m3l (p : D) : (tD p : E × ℝ).1 = (p : E × ℝ).1 :=
    (congrArg Prod.fst (gbQ p)).trans (gWR p)
  have abEj (p : E × ℝ) (hp : p ∉ L.space) : T p = p := by
    rw [f4e, knb p hp]
    simp
  have gwd (x : E) (hx : x ∈ d) : T (x, a) = (x, b) := by
    have haη : a ∈ Icc (-η / 2) (η / 2) := by
      obtain ⟨hal, hau⟩ := abs_le.mp (ha.trans hεη)
      constructor <;> linarith
    have kHK : σ (x, a) = 1 := congrArg Prod.fst (abEh ⟨hx, haη⟩)
    rw [f4e, kHK]
    congr 1
    dsimp [δ]
    ring
  have ccm (x : E) :
      StrictMonoOn (fun t : ℝ => (T (x, t)).2) (Icc (-r) r) := by
    have hcont : Qf (fun t : ℝ => (T (x, t)).2) :=
      continuous_snd.comp (T.continuous.comp (continuous_const.prodMk continuous_id))
    have hinj : Function.Injective (fun t : ℝ => (T (x, t)).2) := by
      intro t s hts
      have heq : T (x, t) = T (x, s) :=
        Prod.ext ((gWR (x, t)).trans (gWR (x, s)).symm) hts
      exact congrArg Prod.snd (T.injective heq)
    have hlo : T (x, -r) = (x, -r) := by
      apply bUC
      intro hp
      rw [show D = K.space ×ˢ Icc (-r) r from rfl,
        interior_prod_eq, interior_Icc] at hp
      exact (lt_irrefl (-r)) hp.2.1
    have hhi : T (x, r) = (x, r) := by
      apply bUC
      intro hp
      rw [show D = K.space ×ˢ Icc (-r) r from rfl,
        interior_prod_eq, interior_Icc] at hp
      exact (lt_irrefl r) hp.2.2
    apply hcont.continuousOn.strictMonoOn_of_injOn_Icc (by linarith) _ hinj.injOn
    rw [hlo, hhi]
    exact neg_le_self hr.le
  have fxo (p : D) (hpq : (p : E × ℝ).1 ∈ q) :
      (tD p : E × ℝ).2 ≤ b ↔ (p : E × ℝ).2 ≤ a := by
    have hmono := ccm (p : E × ℝ).1
    have bgS := congrArg Prod.snd (gwd _ (hqd hpq))
    rw [gbQ]
    constructor
    · intro hp
      by_contra hn
      have hlt := hmono haI p.property.2 (lt_of_not_ge hn)
      change (T ((p : E × ℝ).1, a)).2 <
        (T ((p : E × ℝ).1, (p : E × ℝ).2)).2 at hlt
      rw [bgS] at hlt
      exact (not_le_of_gt hlt) hp
    · intro hp
      exact (hmono.monotoneOn p.property.2 haI hp).trans_eq bgS
  let gD : D ≃ₜ D := e.symm.trans (tD.trans e)
  have hgD : gD.f8 := he.symm.trans (htD.trans he)
  have m3m (p : D) (hp : (p : E × ℝ) ∈ frontier D) : gD p = p := by
    have hn : (e.symm p : E × ℝ) ∉ interior D := by
      intro hi
      have hei := he.mem_interior rfl hi
      rw [e.apply_symm_apply] at hei
      exact hp.2 hei
    have m3n : tD (e.symm p) = e.symm p :=
      Subtype.ext ((gbQ _).trans (bUC _ hn))
    change e (tD (e.symm p)) = p
    rw [m3n, e.apply_symm_apply]
  let G : (E × ℝ) ≃ₜ (E × ℝ) := gD.aY7 bhY.isClosed m3m
  have a7G (p : E × ℝ) (hp : p ∈ D) : G p = (gD ⟨p, hp⟩ : E × ℝ) :=
    gD.bBo bhY.isClosed m3m hp
  have dfn (p : E × ℝ) (hp : p ∉ D) : G p = p :=
    gD.b7E bhY.isClosed m3m hp
  have hGe (p : D) : G (e p : E × ℝ) = (e (tD p) : E × ℝ) := by
    rw [a7G _ (e p).property]
    change (e (tD (e.symm (e p))) : E × ℝ) = _
    rw [e.symm_apply_apply]
  have kdO : ∀ J : SimplicialComplex ℝ (E × ℝ), J.faces.Finite →
      fF (G : E × ℝ → E × ℝ) J.space := by
    obtain ⟨fG, hfG, hfg⟩ := hgD
    have hGD : fF (G : E × ℝ → E × ℝ) D :=
      hfG.congr (fun p hp => (hfg ⟨p, hp⟩).symm.trans (a7G p hp).symm)
    exact hGD.mXl dfn
  have atp (z : E × ℝ) (hz : z ∉ interior C) : G z = z := by
    by_cases hzD : z ∈ D
    · let p : D := e.symm ⟨z, hzD⟩
      have hep : (e p : E × ℝ) = z := congrArg Subtype.val (e.apply_symm_apply ⟨z, hzD⟩)
      have hpL : (p : E × ℝ) ∉ L.space := by
        intro hp
        have h := (hLU hp).2
        change H (p : E × ℝ) ∈ interior C at h
        rw [hHe p, hep] at h
        exact hz h
      have m3n : tD p = p := Subtype.ext ((gbQ p).trans (abEj p hpL))
      rw [← hep, hGe, m3n]
    · exact dfn z hzD
  have hGC : G '' C = C := G.fxp
    (fun z hz => atp z (fun hi => hz (interior_subset hi)))
  have e2V : G '' interior C = interior C :=
    (G.image_interior C).trans (congrArg interior hGC)
  have abEk : G '' (S ∩ {p | p.2 ≤ a}) = S ∩ {p | p.2 ≤ b} := by
    apply Subset.antisymm
    · rintro z ⟨x, ⟨hxS, hxa⟩, rfl⟩
      by_cases hxD : x ∈ D
      · let p : D := e.symm ⟨x, hxD⟩
        have hep : (e p : E × ℝ) = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hxD⟩)
        have hpq : (p : E × ℝ).1 ∈ q := (adi p).mp (hep.symm ▸ hxS)
        rw [← hep, hGe]
        refine ⟨(adi (tD p)).mpr ((m3l p).symm ▸ hpq), ?_⟩
        change (e (tD p) : E × ℝ).2 ≤ b
        rw [ju]
        apply (fxo p hpq).mpr
        have aVM : (p : E × ℝ).2 = x.2 := (ju p).symm.trans (congrArg Prod.snd hep)
        rwa [aVM]
      · rw [dfn x hxD]
        exact ⟨hxS, hxa.trans hab⟩
    · intro z hz
      by_cases hzD : z ∈ D
      · let p : D := e.symm ⟨z, hzD⟩
        let w : D := tD.symm p
        have hep : (e p : E × ℝ) = z := congrArg Subtype.val (e.apply_symm_apply ⟨z, hzD⟩)
        have htw : tD w = p := tD.apply_symm_apply p
        have hpq : (p : E × ℝ).1 ∈ q := (adi p).mp (hep.symm ▸ hz.1)
        have hwq : (w : E × ℝ).1 ∈ q := by
          have h := m3l w
          rw [htw] at h
          exact h ▸ hpq
        refine ⟨e w, ⟨(adi w).mpr hwq, ?_⟩, ?_⟩
        · change (e w : E × ℝ).2 ≤ a
          rw [ju]
          apply (fxo w hwq).mp
          rw [htw, ← ju p, hep]
          exact hz.2
        · rw [hGe, htw, hep]
      · have hza : z.2 ≤ a := by
          by_contra hn
          have hzI : z.2 ∈ Icc (-r) r :=
            ⟨haI.1.trans (le_of_lt (lt_of_not_ge hn)), hz.2.trans hbI.2⟩
          exact hzD (sW ⟨hz.1, hzI⟩)
        exact ⟨z, ⟨hz.1, hza⟩, dfn z hzD⟩
  have abEl : G '' bMG e d a = bMG e d b := by
    apply Subset.antisymm
    · rintro z ⟨x, ⟨p, hpd, hpa, rfl⟩, rfl⟩
      refine ⟨tD p, (m3l p).symm ▸ hpd, ?_, (hGe p).symm⟩
      rw [gbQ]
      have heq : (p : E × ℝ) = ((p : E × ℝ).1, a) := Prod.ext rfl hpa
      rw [heq, gwd _ hpd]
    · rintro z ⟨p, hpd, hpb, rfl⟩
      let p₀ : D := ⟨((p : E × ℝ).1, a), p.property.1, haI⟩
      have htp : tD p₀ = p := by
        apply Subtype.ext
        rw [gbQ, gwd _ hpd]
        exact Prod.ext rfl hpb.symm
      refine ⟨e p₀, ⟨p₀, hpd, rfl, rfl⟩, ?_⟩
      rw [hGe, htp]
  have abEm : G '' {p : E × ℝ | p.2 ≤ a} ⊆ {p | p.2 ≤ b} := by
    rintro z ⟨x, hxa, rfl⟩
    change x.2 ≤ a at hxa
    by_cases hxD : x ∈ D
    · let p : D := e.symm ⟨x, hxD⟩
      have hep : (e p : E × ℝ) = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hxD⟩)
      change (G x).2 ≤ b
      rw [← hep, hGe, ju, gbQ, f4e]
      have aVM : (p : E × ℝ).2 = x.2 :=
        (ju p).symm.trans (congrArg Prod.snd hep)
      have d2R : σ p ≤ 1 := (aUM p).2
      have hmul := mul_le_mul_of_nonneg_left d2R hδ
      dsimp [δ] at hmul ⊢
      rw [aVM]
      nlinarith
    · rw [dfn x hxD]
      exact hxa.trans hab
  obtain ⟨B, hB, hBC, gbR, hBE⟩ := hcap
  have fq :
      G '' (bMG e d a ∪ (S ∩ {p | p.2 ≤ a})) =
        bMG e d b ∪ (S ∩ {p | p.2 ≤ b}) := by
    rw [image_union, abEl, abEk]
  have hB' := hB.m3o G kdO
  rw [fq] at hB'
  have knc := G.rhE
    (V := (ℝ × ℝ) × ℝ) kdO hGC (Icc (-1 : ℝ) 1) (1 : ℝ)
      (interior B) (bMG e d a ∪ (S ∩ {p | p.2 ≤ a}))
  simp only [← Set.prod_singleton, G.image_interior, fq] at knc
  refine ⟨G '' B, hB', (image_mono hBC).trans e2V.subset,
    (image_mono gbR).trans abEm, knc.mpr hBE⟩
theorem bHe.abEn
    {F : Type*} [Qb F] [Qc ℝ F] [FiniteDimensional ℝ F]
    {S C d T : Set F} {A : F → ℝ} {c : ℝ}
    (hcap : bHe S C d A c)
    (hdim : Module.finrank ℝ F = 3)
    (hT : c8 ((ℝ × ℝ) × ℝ) T (d ∪ (S ∩ {x | c ≤ A x})))
    (hTE : c8 ((ℝ × ℝ) × ℝ)
      (frontier (C ×ˢ Icc (-1 : ℝ) 1) \ interior T ×ˢ {1})
      ((d ∪ (S ∩ {x | c ≤ A x})) ×ˢ {(1 : ℝ)}))
    (hd : c8 (ℝ × ℝ) d (S ∩ {x | A x = c}))
    (aiW : d ⊆ {x | A x = c}) (cnE : d ∩ S = S ∩ {x | A x = c})
    (gbS : T ⊆ {x | c ≤ A x}) (fxo : T ∩ {x | A x = c} = d)
    (jG : (S ∩ {x | A x < c}).Nonempty)
    (j4 : (S ∩ {x | c < A x}).Nonempty) (hTC : T ⊆ interior C)
    (K : SimplicialComplex ℝ F) (hK : K.faces.Finite)
    (hC : Qe C) (a3t : Convex ℝ C) (aYC : (interior C).Nonempty)
    (hKC : K.space = C) : Set.bY7 S C := by
  obtain ⟨B, hB, hBC, gbR, hBE⟩ := hcap
  exact Set.bY7.abEo A hdim hB hT hBE hTE hd
    aiW cnE gbR gbS fxo jG j4 hBC hTC K hK hC a3t aYC hKC
end PoincareMT.aY.a3B
end
section
open Set Metric Geometry
namespace PoincareMT.aY
variable {E : Type*} [Qb E] [Qc ℝ E]
theorem rj1 {S C D : Set E}
    (aMn : bY7 S C)
    (hD : IsClosed D) (hne : (interior D).Nonempty)
    (hDf : frontier D = S) (hDC : D ⊆ interior C) :
    c8 ((ℝ × ℝ) × ℝ) D S := by
  obtain ⟨U, hU, hUc, hUf, hUC, hUB, hUE⟩ := aMn
  have hVf : frontier (interior D) ⊆ S := hDf ▸ frontier_interior_subset
  have hVU : interior D ⊆ U := by
    intro x hx
    by_contra hxU
    let Z := frontier (C ×ˢ Icc (-1 : ℝ) 1)
    let Q : Set Z := (Subtype.val : Z → E × ℝ) ⁻¹'
      ((Z \ U ×ˢ {1}) \ S ×ˢ {1})
    let W : Set Z := (Subtype.val : Z → E × ℝ) ⁻¹' (interior D ×ˢ {1})
    have hQ : IsPreconnected Q := by
      apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
      have hsubset : ((Z \ U ×ˢ {(1 : ℝ)}) \ S ×ˢ {1}) ⊆ Z :=
        sdiff_subset.trans sdiff_subset
      rw [image_preimage_eq_of_subset (by simpa using hsubset)]
      exact hUE.bnp.isPreconnected
    have hW : IsOpen W :=
      gTs isOpen_interior (interior_subset.trans hDC)
    have hWf : frontier W ⊆ (Subtype.val : Z → E × ℝ) ⁻¹' (S ×ˢ {1}) := by
      rw [mN8 isOpen_interior (interior_subset.trans hDC)]
      exact preimage_mono (prod_mono hVf subset_rfl)
    have hdis : Disjoint (frontier W) Q :=
      Set.disjoint_left.mpr fun _ hz hq => hq.2 (hWf hz)
    have hxC : x ∈ C := interior_subset (hDC (interior_subset hx))
    have ci3 : (x, (1 : ℝ)) ∈ Z :=
      dgS (Subset.rfl : C ⊆ C) ⟨hxC, rfl⟩
    have hxS : x ∉ S := by
      rw [← hDf]
      exact fun hf => hf.2 hx
    have hQW : (Q ∩ W).Nonempty := by
      refine ⟨⟨(x, 1), ci3⟩, ⟨⟨ci3, ?_⟩, ?_⟩, hx, rfl⟩
      · exact fun h => hxU h.1
      · exact fun h => hxS h.1
    have a1B : Q ⊆ W := hQ.aTT hW hdis hQW
    have fuB : (x, (-1 : ℝ)) ∈ Z := by
      dsimp [Z]
      rw [frontier_prod_eq, frontier_Icc (by norm_num : (-1 : ℝ) ≤ 1)]
      exact Or.inl ⟨subset_closure hxC, by simp⟩
    have iQr : (⟨(x, -1), fuB⟩ : Z) ∈ Q := by
      refine ⟨⟨fuB, ?_⟩, ?_⟩ <;> intro h <;> norm_num at h
    have hbad := (a1B iQr).2
    norm_num at hbad
  have hUV : U ⊆ interior D := by
    apply hUc.isPreconnected.aTT isOpen_interior
    · apply Set.disjoint_left.mpr
      intro x hx hxU
      have hxF : x ∈ frontier U := hUf.symm ▸ hVf hx
      exact hxF.2 (hU.interior_eq.symm ▸ hxU)
    · obtain ⟨x, hx⟩ := hne
      exact ⟨x, hVU hx, hx⟩
  have hDU : D = closure U := by
    apply Subset.antisymm
    · intro x hx
      by_cases hxi : x ∈ interior D
      · exact subset_closure (hVU hxi)
      · have hxS : x ∈ S := hDf ▸ (show x ∈ frontier D from ⟨subset_closure hx, hxi⟩)
        exact frontier_subset_closure (hUf.symm ▸ hxS)
    · exact closure_minimal (hUV.trans interior_subset) hD
  rwa [← hDU] at hUB
end PoincareMT.aY
end
section
open Set Geometry alF
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem abHj
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hbound : ∀ t ∈ K.faces, t.card ≤ 3)
    (s : Bool → Finset E) (hs : ∀ j, s j ∈ K.faces) (hcard : ∀ j, (s j).card = 3)
    (a p : Bool → E)
    (ha : ∀ j, a j ∈ intrinsicInterior ℝ (convexHull ℝ (s j : Set E)))
    (hp : ∀ j, p j ∈ intrinsicInterior ℝ (convexHull ℝ (s j : Set E)))
    (f : Bool → ((ℝ × ℝ) × ℝ) ≃ᴬ[ℝ] E) (hfzero : ∀ j, f j 0 = a j)
    {R : ℝ} (hR : 0 < R)
    (awY : ∀ j x, x ∈ box R → (f j x ∈ K.space ↔ x.2 = 0))
    (L : Bool → E ≃L[ℝ] ((ℝ × ℝ) × ℝ))
    (bRR : ∀ j x, (L j (f j x)).2 = x.2)
    (A : E →ₗ[ℝ] ℝ) (hA : A ≠ 0) (hdim : Module.finrank ℝ E = 3)
    (ju : ∀ j x, (L j x).1.1 = A x)
    (bJQ : ∀ j x, A (f j x) = x.1.1)
    {d : Set E} (hd : c8 (ℝ × ℝ) d (K.space ∩ {x | A x = 0}))
    (aiW : d ⊆ {x | A x = 0})
    (as2 : ∀ j x, x ∈ box R → x.1.1 = 0 → (f j x ∈ d ↔ 0 ≤ x.2))
    (B : SimplicialComplex ℝ E) (hB : B.faces.Finite)
    {C : Set E} (hC : Qe C) (hcv : Convex ℝ C)
    (hBC : B.space = C) (hzero : (0 : E) ∈ interior C)
    (Z : Finset (E →ₗ[ℝ] ℝ)) (hZ : C = {x | ∀ Q ∈ Z, Q x ≤ 1})
    (hpC : ∀ j, p j ∈ frontier C) (hpne : p false ≠ p true)
    {n : ℕ} (P : Polygon E (n + 3)) (hP : P.vH)
    (amM : Function.Injective P) (hPS : P.boundary ℝ = frontier C ∩ K.space)
    (a35 : P.boundary ℝ ∩ {x | A x = 0} = {p false, p true})
    (gb6 : ∃ x ∈ P.boundary ℝ, A x < 0)
    (iYD : ∃ x ∈ P.boundary ℝ, 0 < A x)
    (σ : Bool → ℝ) (bKs : σ false < 0) (a6u : 0 < σ true)
    (hLp : ∀ j, L j (p j) = ((0, σ j), 0))
    (ε : Bool → ℝ) (hε : ∀ j, 0 < ε j) :
    ∃ (T : SimplicialComplex ℝ ((ℝ × ℝ) × ℝ))
      (H : frontier C ≃ₜ frontier T.space)
      (ψ : Bool → (ℝ × ℝ) → E) (r : Bool → ℝ) (O : Bool → Set E),
      T.faces.Finite ∧ Qe T.space ∧ Convex ℝ T.space ∧
      (0 : (ℝ × ℝ) × ℝ) ∈ interior T.space ∧ H.f8 ∧
      (∀ j, Qf (ψ j) ∧ Function.Injective (ψ j) ∧ ψ j 0 = p j ∧
        r j ∈ Ioo 0 (ε j) ∧ fF (ψ j) (base (r j)) ∧
        ψ j '' base (r j) ⊆ frontier C ∧
        (∀ x, A (ψ j x) = x.1) ∧
        (∀ x, (L j (ψ j x)).1.1 = x.1) ∧
        (∀ x, (L j (ψ j x)).2 = x.2) ∧
        IsOpen (O j) ∧ p j ∈ O j ∧ frontier C ∩ O j ⊆ ψ j '' base (r j) ∧
        ∀ i : Bool × Bool,
          cjn (ψ j) (frontier C) K.space
            (frontier C ∩ (K.space ∪ {x | A x = 0})) (p j) (p (!j)) A
            (if i.1 then -r j else r j) (if i.2 then -r j else r j)) ∧
      (∀ i j (x : frontier C), (x : E) ∈ ψ j '' c5P (r j) i →
        (H x : (ℝ × ℝ) × ℝ) = L j x) ∧
      (∀ x : frontier C, 0 ≤ A x ↔ 0 ≤ (H x : (ℝ × ℝ) × ℝ).1.1) ∧
      (∀ x : frontier C, A x ≤ 0 ↔ (H x : (ℝ × ℝ) × ℝ).1.1 ≤ 0) ∧
      ∀ x : frontier C, (x : E) ∈ K.space ↔ (H x : (ℝ × ℝ) × ℝ).2 = 0 := by
  let ratio : ℝ := σ true / (-σ false)
  have hratio : 0 < ratio := div_pos a6u (neg_pos.mpr bKs)
  have abRZ : ratio * σ false = -σ true := by
    change (σ true / (-σ false)) * σ false = -σ true
    rw [div_neg, neg_mul, div_mul_cancel₀ _ bKs.ne]
  have hpq : (((0 : ℝ), σ true), (0 : ℝ)) =
      -(ratio • (((0 : ℝ), σ false), (0 : ℝ))) := by
    simp only [Prod.smul_mk, smul_eq_mul, mul_zero, abRZ, Prod.neg_mk, neg_zero, neg_neg]
  obtain ⟨T, U₀, U₁, hT, hD, brQ, asP, hU₀, hpU₀, hU₁, h8X,
    dIz, _, _, aJg, ctT, hpD₀, hpD₁⟩ :=
    abR3 Z hZ (L false) (L true)
      hratio hpq (hpC false) (hpC true) (hLp false) (hLp true)
  let V : Bool → Set ((ℝ × ℝ) × ℝ) := fun j => if j then U₁ else U₀
  have hV (j : Bool) : IsOpen (V j) := by
    cases j
    · exact hU₀
    · exact hU₁
  have hpV (j : Bool) : L j (p j) ∈ V j := by
    cases j
    · change L false (p false) ∈ U₀
      rw [hLp false]
      exact hpU₀
    · change L true (p true) ∈ U₁
      rw [hLp true]
      exact h8X
  have cW (j : Bool) : frontier T.space ∩ V j = (L j '' frontier C) ∩ V j := by
    cases j
    · exact aJg
    · exact ctT
  have hpD (j : Bool) : L j (p j) ∈ frontier T.space := by
    cases j
    · simpa only [hLp false] using hpD₀
    · simpa only [hLp true] using hpD₁
  have hσ (j : Bool) : σ j ≠ 0 := by
    cases j
    · exact bKs.ne
    · exact a6u.ne'
  obtain ⟨ψ, r, O, δ, amm, htarget, hdis, bc2⟩ :=
    K.abR4 hK hbound s hs hcard a p ha hp
      f hfzero hR awY L bRR A hA hdim ju bJQ hd aiW as2
      Z hZ hpC hpne σ hσ hLp T.space V hV hpV dIz cW ε hε
  simp only [forall_and] at amm
  rcases amm with ⟨hψ, hinj, aV4, hr, hPL, aek, dJW,
    fO, hlast, hO, hpO, hOP, hδ, _, kH, afR⟩
  obtain ⟨H, hH, aas, hpos, hneg, adH⟩ :=
    B.abR5 hB hC hcv hBC hzero A hA hdim
      P hP amM hPS p hpne a35 gb6 iYD hd aiW ψ hinj aV4 r
      (fun j => (hr j).1) dJW (fun i j => afR j i) δ hδ kH L fO hlast
      T hT hD brQ rfl asP σ bKs a6u hLp hpD htarget hdis bc2
  refine ⟨T, H, ψ, r, O, hT, hD, brQ, asP, hH, ?_, aas, hpos, hneg, adH⟩
  intro j
  exact ⟨hψ j, hinj j, aV4 j, hr j, hPL j, aek j, dJW j,
    fO j, hlast j, hO j, hpO j, hOP j, afR j⟩
end Geometry.SimplicialComplex
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable {F : kW.{u}} {T : ℝ} {hT : T ∈ F.lG}
  [Nonempty (F.slice T).carrier]
namespace auV
variable {i : Fin (F.event T hT).w6} (P : auV F T hT i)
theorem qJY (x : cwf F T hT)
    (hx : x.val ∈ P.ball.map '' Metric.ball (0 : cZ) 2) :
    (F.event T hT).abT.inverse x.val ∈
      P.collar '' (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 0) := by
  obtain ⟨z, hz, hzx⟩ := hx
  have o9 : 1 < ‖z‖ := (P.iLz hz).mp (hzx.symm ▸ x.property)
  have hinner : ‖z‖ < 2 := by simpa only [Metric.mem_ball, dist_zero_right] using hz
  have hs : 1 - ‖z‖ ∈ Set.Ioo (-1 : ℝ) 0 := by
    constructor <;> linarith
  have heq := P.cKM (aAq z) (1 - ‖z‖) hs
  rw [show 1 - (1 - ‖z‖) = ‖z‖ by ring, cLi, hzx] at heq
  exact ⟨(aAq z, 1 - ‖z‖), ⟨Set.mem_univ _, hs⟩, heq⟩
end auV
variable (F T hT) (P : ∀ i, auV F T hT i)
theorem aahh (i j : Fin (F.event T hT).w6) (hij : i ≠ j) :
    Disjoint ((P i).ball.map '' Metric.ball (0 : cZ) 2)
      ((P j).ball.map '' Metric.ball (0 : cZ) 2) := by
  apply Set.disjoint_left.mpr
  intro x hxi hxj
  have hx : x ∈ cwf F T hT := aaf3 F T hT P i j hij x hxi hxj
  have hni := (P i).qJY ⟨x, hx⟩ hxi
  have hnj := (P j).qJY ⟨x, hx⟩ hxj
  have hsub : (Set.univ : Set aZ) ×ˢ Set.Ioo (-1 : ℝ) 0 ⊆
      Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1 :=
    fun z hz => ⟨hz.1, hz.2.1, hz.2.2.trans zero_lt_one⟩
  exact Set.disjoint_left.mp ((P i).f4P (P j) hij)
    (Set.image_mono hsub hni) (Set.image_mono hsub hnj)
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
theorem f5m
    (S : Set (Fin (F.event T hT).w6)) (y : aEE F T hT P S)
    (a : S × Bool) (x : auW) :
    aNk F T hT P S y = a5Z F T hT P S (.inr a) x ↔
      1 < ‖x.val‖ ∧ y = aL9 F T hT P S a x := by
  constructor
  · intro h
    let z : blE F T hT P S (.inl y) :=
      ⟨chartAt cZ y y,
        (chartAt cZ y).map_source (mem_chart_source _ y)⟩
    have hz := cLk F T hT P S y z
    rw [eA9] at hz
    have hrel := (dXa F T hT P S).bZv (.inl y) (.inr a) z x
      |>.mp (hz.symm.trans h)
    have hc := (c4h (a9w F T hT P S)
      (i := .inl y) (j := .inr a) (by simp) z x).mp hrel
    have hx := hc.2.1
    change x ∈ (aL9 F T hT P S a).source at hx
    rw [eA8] at hx
    refine ⟨hx, ?_⟩
    have heq := hc.2.2
    change a9w F T hT P S (.inl y) z =
      aL9 F T hT P S a x at heq
    rwa [eA9] at heq
  · rintro ⟨hx, rfl⟩
    exact gPQ F T hT P S a x hx
theorem aaiI (y : azS F T hT)
    (i : Fin (F.event T hT).w6) (x : auW) :
    azT F T hT P y = bue F T hT P (.inr i) x ↔
      1 < ‖x.val‖ ∧ y = (P i).aL8 x := by
  constructor
  · intro h
    let z : a9x F T hT (.inl y) :=
      ⟨chartAt cZ y y,
        (chartAt cZ y).map_source (mem_chart_source _ y)⟩
    have hz := dHC F T hT P y z
    rw [eBg] at hz
    have hrel := (dXh F T hT P).bZv (.inl y) (.inr i) z x
      |>.mp (hz.symm.trans h)
    have hc := (c4h (a8g F T hT P)
      (i := .inl y) (j := .inr i) (by simp) z x).mp hrel
    have hx := hc.2.1
    change x ∈ (P i).aL8.source at hx
    rw [(P i).eZN] at hx
    refine ⟨hx, ?_⟩
    have heq := hc.2.2
    change a8g F T hT P (.inl y) z = (P i).aL8 x at heq
    rwa [eBg] at heq
  · rintro ⟨hx, rfl⟩
    exact gQh F T hT P i x hx
end PoincareMT.M38
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M38
noncomputable def a5Y (B D : l5.{u}) :
    l5.{u} := by
  letI : MeasurableSpace (B.carrier ⊕ D.carrier) :=
    borel (B.carrier ⊕ D.carrier)
  letI : RegularSpace (B.carrier ⊕ D.carrier) := by
    refine RegularSpace.of_hasBasis
      (ι := fun x => match x with
        | .inl _ => Set B.carrier
        | .inr _ => Set D.carrier)
      (p := fun x i => match x with
        | .inl b => i ∈ 𝓝 b ∧ IsClosed i
        | .inr d => i ∈ 𝓝 d ∧ IsClosed i)
      (s := fun x i => match x with
        | .inl _ => Sum.inl '' i
        | .inr _ => Sum.inr '' i) ?_ ?_
    · intro x
      cases x with
      | inl x =>
          rw [nhds_inl]
          exact (closed_nhds_basis x).map
            (Sum.inl : B.carrier → B.carrier ⊕ D.carrier)
      | inr x =>
          rw [nhds_inr]
          exact (closed_nhds_basis x).map
            (Sum.inr : D.carrier → B.carrier ⊕ D.carrier)
    · intro x i hi
      cases x with
      | inl x =>
          rw [isClosed_sum_iff]
          constructor
          · rw [preimage_image_eq _ Sum.inl_injective]
            exact hi.2
          · rw [preimage_inr_image_inl]
            exact isClosed_empty
      | inr x =>
          rw [isClosed_sum_iff]
          constructor
          · rw [preimage_inl_image_inr]
            exact isClosed_empty
          · rw [preimage_image_eq _ Sum.inr_injective]
            exact hi.2
  exact {
    carrier := B.carrier ⊕ D.carrier
    topologicalSpace := inferInstance
    measurableSpace := inferInstance
    borelSpace := ⟨rfl⟩
    chartedSpace := inferInstance
    isManifold := inferInstance
    t2Space := inferInstance
    t3Space := inferInstance
    abd := inferInstance }
noncomputable def f4N (B D : l5.{u})
    (hB : Nonempty B.carrier) :
    ak4 B (a5Y B D) Set.univ
      (Set.range (Sum.inl : B.carrier → (a5Y B D).carrier)) := by
  classical
  let b₀ : B.carrier := Classical.choice hB
  let inverse : (a5Y B D).carrier → B.carrier :=
    Sum.elim id (fun _ => b₀)
  refine {
    map := Sum.inl
    inverse := inverse
    aoi := by
      change Sum.inl '' (Set.univ : Set B.carrier) =
        Set.range (Sum.inl : B.carrier → (a5Y B D).carrier)
      simp
    axZ := ?_
    tA := ?_
    z7 := ?_
    agA := ?_
    yF := ?_ }
  · apply Set.eq_univ_of_forall
    intro x
    exact ⟨Sum.inl x, Set.mem_range_self _, by simp [inverse]⟩
  · intro x _
    rfl
  · rintro _ ⟨x, rfl⟩
    change Sum.inl (inverse (Sum.inl x)) = Sum.inl x
    rfl
  · change ContMDiffOn (𝓡 3) (𝓡 3) ∞
      (Sum.inl : B.carrier → (a5Y B D).carrier) Set.univ
    exact ContMDiff.inl.contMDiffOn
  · exact (ContMDiff.sumElim contMDiff_id contMDiff_const).contMDiffOn
noncomputable def mzG (B D : l5.{u})
    (hD : Nonempty D.carrier) :
    ak4 D (a5Y B D) Set.univ
      (Set.range (Sum.inr : D.carrier → (a5Y B D).carrier)) := by
  classical
  let d₀ : D.carrier := Classical.choice hD
  let inverse : (a5Y B D).carrier → D.carrier :=
    Sum.elim (fun _ => d₀) id
  refine {
    map := Sum.inr
    inverse := inverse
    aoi := by
      change Sum.inr '' (Set.univ : Set D.carrier) =
        Set.range (Sum.inr : D.carrier → (a5Y B D).carrier)
      simp
    axZ := ?_
    tA := ?_
    z7 := ?_
    agA := ?_
    yF := ?_ }
  · apply Set.eq_univ_of_forall
    intro x
    exact ⟨Sum.inr x, Set.mem_range_self _, by simp [inverse]⟩
  · intro x _
    rfl
  · rintro _ ⟨x, rfl⟩
    change Sum.inr (inverse (Sum.inr x)) = Sum.inr x
    rfl
  · change ContMDiffOn (𝓡 3) (𝓡 3) ∞
      (Sum.inr : D.carrier → (a5Y B D).carrier) Set.univ
    exact ContMDiff.inr.contMDiffOn
  · exact (ContMDiff.sumElim contMDiff_const contMDiff_id).contMDiffOn
noncomputable def qFH (B D : l5.{u})
    (hB : Nonempty B.carrier) (hD : Nonempty D.carrier) :
    aAF ![B, D] (a5Y B D) := by
  refine {
    region := ![
      Set.range (Sum.inl : B.carrier → (a5Y B D).carrier),
      Set.range (Sum.inr : D.carrier → (a5Y B D).carrier)]
    aKS := ?_
    by2 := ?_
    identify := fun i =>
      Fin.cases (f4N B D hB)
        (fun j => Fin.cases (mzG B D hD)
          (fun k => Fin.elim0 k) j) i
    pairwise_disjoint := ?_
    cover := ?_ }
  · intro i
    fin_cases i
    · exact isOpen_range_inl
    · exact isOpen_range_inr
  · intro i
    fin_cases i
    · exact isClosed_range_inl
    · exact isClosed_range_inr
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact Set.isCompl_range_inl_range_inr.disjoint
    · exact Set.isCompl_range_inl_range_inr.symm.disjoint
    · exact (hij rfl).elim
  · apply Set.eq_univ_of_forall
    intro x
    cases x with
    | inl x =>
        exact Set.mem_iUnion.mpr ⟨0, Set.mem_range_self x⟩
    | inr x =>
        exact Set.mem_iUnion.mpr ⟨1, Set.mem_range_self x⟩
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
def bQD :
    TopologicalSpace.Opens (F.slice (F.event T hT).kQ).carrier :=
  ⟨interior (F.event T hT).acu, isOpen_interior⟩
def fsn :
    bQD F T hT ≃ₜ cwf F T hT where
  toFun := fun x => ⟨(F.event T hT).abT.map x.val,
    (kaX F T hT).subset (Set.mem_image_of_mem _ x.property)⟩
  invFun := fun x => ⟨(F.event T hT).abT.inverse x.val,
    (qH6 F T hT).subset
      (Set.mem_image_of_mem _ x.property)⟩
  left_inv := fun x => Subtype.ext ((gP9 F T hT).tA x.property)
  right_inv := fun x => Subtype.ext ((gP9 F T hT).z7 x.property)
  continuous_toFun :=
    (gP9 F T hT).agA.continuousOn.domRestrict.subtype_mk _
  continuous_invFun :=
    (gP9 F T hT).yF.continuousOn.domRestrict.subtype_mk _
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
  (x : azS F T hT)
  (c4m : ∀ i, ConnectedComponents.mk (P i).bDM ≠ ConnectedComponents.mk x)
noncomputable local instance unattachedChartedSpace :
    ChartedSpace cZ (bDO F T hT P) :=
  f5a F T hT P
include c4m
theorem mCj :
    connectedComponent (azT F T hT P x) ⊆
      Set.range (azT F T hT P) := by
  rw [eZM]
  intro q hq hcap
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hcap
  obtain ⟨z, rfl⟩ := aafs F T hT P i hi
  apply c4m i
  apply (gPS F T hT P).injective
  change ConnectedComponents.mk (azT F T hT P (P i).bDM) =
    ConnectedComponents.mk (azT F T hT P x)
  exact (mAP F T hT P i z).symm.trans
    (ConnectedComponents.coe_eq_coe'.mpr hq)
theorem aai3 {q : bDO F T hT P}
    (hq : q ∈ connectedComponent (azT F T hT P x)) :
    dfM F T hT P q ∈ connectedComponent x := by
  rw [← qHo F T hT P x]
  change azT F T hT P (dfM F T hT P q) ∈
    connectedComponent (azT F T hT P x)
  rw [gP1 F T hT P
    (mCj F T hT P x c4m hq)]
  exact hq
noncomputable def qKB :
    Diffeomorph (𝓡 3) (𝓡 3)
      (av7 (bcU (F.slice (F.event T hT).kQ)
        (azS F T hT)) x).carrier
      (av7 (aN6 F T hT P)
        (azT F T hT P x)).carrier ∞ := by
  let O := bcU (F.slice (F.event T hT).kQ) (azS F T hT)
  let Q := aN6 F T hT P
  let forward : (av7 O x).carrier →
      (av7 Q (azT F T hT P x)).carrier :=
    fun y => ⟨azT F T hT P y.val,
      (f5b F T hT P).continuous.image_connectedComponent_subset x
        (Set.mem_image_of_mem _ y.property)⟩
  let inverse : (av7 Q (azT F T hT P x)).carrier →
      (av7 O x).carrier := fun q =>
    ⟨dfM F T hT P q.val,
      aai3 F T hT P x c4m q.property⟩
  refine {
    toEquiv := {
      toFun := forward
      invFun := inverse
      left_inv := fun y => Subtype.ext (gP2 F T hT P y.val)
      right_inv := fun q => Subtype.ext (gP1 F T hT P
        (mCj F T hT P x c4m q.property)) }
    contMDiff_toFun := ?_
    contMDiff_invFun := ?_ }
  · apply (ContMDiff.subtypeVal_comp_iff
      (bDL Q (azT F T hT P x)) forward).mp
    exact (mAR F T hT P).comp
      (contMDiff_subtype_val (U := bDL O x))
  · apply (ContMDiff.subtypeVal_comp_iff (bDL O x) inverse).mp
    exact (qI9 F T hT P).comp_contMDiff
      (contMDiff_subtype_val (U := bDL Q (azT F T hT P x)))
      (fun q => mCj F T hT P x c4m q.property)
theorem aai4 :
    Qe (connectedComponentIn (F.event T hT).acuᶜ x.val) := by
  let O := bcU (F.slice (F.event T hT).kQ) (azS F T hT)
  let Q := aN6 F T hT P
  let d := qKB F T hT P x c4m
  have hc := kad Q (kaJ F T hT P)
    (azT F T hT P x)
  have hcO : Qe (Set.univ : Set (av7 O x).carrier) := by
    rw [← Set.image_univ_of_surjective d.symm.surjective]
    exact hc.image d.symm.continuous
  have qKC := hcO.image
    (continuous_subtype_val.comp (continuous_subtype_val :
      Qf (Subtype.val : (av7 O x).carrier → O.carrier)))
  have hrange : (fun y : (av7 O x).carrier => y.val.val) '' Set.univ =
      connectedComponentIn (F.event T hT).acuᶜ x.val := by
    rw [connectedComponentIn_eq_image
      (show x.val ∈ (F.event T hT).acuᶜ from x.property)]
    ext y
    constructor
    · rintro ⟨z, _, rfl⟩
      exact ⟨z.val, z.property, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, Set.mem_univ _, rfl⟩
  change IsCompact ((fun y : (av7 O x).carrier => y.val.val) '' Set.univ) at qKC
  rwa [hrange] at qKC
theorem qKA :
    connectedComponentIn (F.event T hT).acuᶜ x.val = connectedComponent x.val := by
  let : LocallyConnectedSpace (F.slice (F.event T hT).kQ).carrier :=
    ChartedSpace.locallyConnectedSpace cZ _
  have hopen := (F.event T hT).bq8.isClosed.isOpen_compl.connectedComponentIn
    (x := x.val)
  have hclosed := (aai4 F T hT P x c4m).isClosed
  exact Set.Subset.antisymm
    (isPreconnected_connectedComponentIn.subset_connectedComponent
      (mem_connectedComponentIn x.property))
    ((show IsClopen (connectedComponentIn (F.event T hT).acuᶜ x.val) from
      ⟨hclosed, hopen⟩).connectedComponent_subset (mem_connectedComponentIn x.property))
end PoincareMT.M38
end
