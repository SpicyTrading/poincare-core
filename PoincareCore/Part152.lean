/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Data.Nat.Pairing
import Mathlib.Topology.Connected.Clopen
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Topology.Piecewise
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.MeanInequalitiesPow
import PoincareCore.Part147
import PoincareCore.Part148
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => TangentSpace
local notation:max "Qd" => ChartedSpace
local notation:max "Qe" => IsManifold
local notation:max "Qf" => ContMDiffOn
local notation:max "Qg" => ContDiff
local notation:max "Qh" => ContDiffAt
local notation:max "Qi" => IsCompact
local notation:max "Qj" => NormedAddCommGroup
local notation:max "Qk" => MeasurableSpace
local notation:max "Ql" => HasDerivAt
local notation:max "Qm" => HasCompactSupport
local notation:max "Qn" => ContinuousOn
local notation:max "Qo" => ContMDiff
local notation:max "Qp" => ContMDiffAt
local notation:max "Qq" => BorelSpace
local notation:max "Qr" => IsContinuousRiemannianBundle
local notation:max "Qs" => NormedSpace
local notation:max "Qt" => Continuous
local notation:max "Qu" => MDifferentiableAt
local notation:max "Qv" => HasFDerivAt
local notation:max "Qw" => ContDiffOn
local notation:max "Qx" => OrthonormalBasis
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.dVv.measurableSpace Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle BigOperators Topology
universe u
namespace PoincareMT.d9
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qk M] [Qq M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M} (N : d9 g)
theorem wkq
    {z : e8} (hz : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (v w : aiK z) :
    |N.azh z v w - ada 0 z v w| ≤
      N.epsilon * Real.sqrt (ada 0 z v v) *
        Real.sqrt (ada 0 z w w) := by
  let : Bundle.RiemannianBundle (aiK : e8 → Type _) :=
    ⟨a6J.toRiemannianMetric⟩
  let c := chartAt (Qa ℝ (Fin 2)) z.1
  let p : n6 := (c z.1, z.2)
  let x : e8 := (c.symm p.1, p.2)
  let b := ctJ z.1 p
  let : FiniteDimensional ℝ (aiK x) := Module.Finite.of_basis b
  let D := mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO x
  let A : aiK x →ₗ[ℝ] aiK x →ₗ[ℝ] ℝ :=
    (N.scale⁻¹ ^ 2) • (g.inner (N.cO x)).toBilinForm.comp
      D.toLinearMap D.toLinearMap - (a6J.inner x).toBilinForm
  have a99 : Matrix.of (fun i j => inner ℝ (b i) (b j)) =
      ab6 0 c p := by
    ext i j
    simp only [Matrix.of_apply, b, cgj]
    exact dRn z.1 p i j
  have hcoef (i j : Fin 3) : A (b i) (b j) =
      vh N.azh c p i j -
        ab6 0 c p i j := by
    change N.scale⁻¹ ^ 2 * oP g N.cO x
      (b i) (b j) - a6J.inner x (b i) (b j) = _
    rw [b6z]
    simp only [b, cgj]
    rfl
  have hA : (∑ i : Fin 2 → Fin 3, ∑ j : Fin 2 → Fin 3,
      (∏ r, (Matrix.of (fun i j => inner ℝ (b i) (b j)))⁻¹ (i r) (j r)) *
        A (b (i 0)) (b (i 1)) * A (b (j 0)) (b (j 1))) ≤ N.epsilon ^ 2 := by
    simp only [a99, hcoef]
    exact (N.pfM hz).le
  have hx : x = z := by
    apply Prod.ext
    · exact c.left_inv (mem_chart_source _ z.1)
    · rfl
  have hbound : ∀ v w : aiK x,
      |N.azh x v w - ada 0 x v w| ≤
        N.epsilon * Real.sqrt (ada 0 x v v) *
          Real.sqrt (ada 0 x w w) := by
    intro v w
    have h := fgM
      (gDu A) b N.epsilon_pos.le hA ![v, w]
    have hnorm (a : aiK x) :
        Real.sqrt (ada 0 x a a) = ‖a‖ := by
      rw [← b6z]
      exact norm_eq_sqrt_real_inner a |>.symm
    simp only [gDu, MultilinearMap.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.prod_univ_two] at h
    change |N.azh x v w - a6J.inner x v w| ≤
      N.epsilon * (‖v‖ * ‖w‖) at h
    simpa only [b6z, hnorm, mul_assoc] using h
  exact Eq.mp (congrArg (fun y : e8 =>
    ∀ v w : aiK y,
      |N.azh y v w - ada 0 y v w| ≤
        N.epsilon * Real.sqrt (ada 0 y v v) *
          Real.sqrt (ada 0 y w w)) hx) hbound v w
theorem wkr
    {z : e8} (hz : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (v : aiK z)
    (hv : oP g N.cO z v v = 1) :
    N.scale * Real.sqrt (ada 0 z v v) ≤ 2 := by
  have hnonneg : 0 ≤ ada 0 z v v := by
    dsimp only [ada]
    nlinarith [real_inner_self_nonneg (x := mfderiv (𝓡 2) (𝓡 3)
      (fun q : aZ => q.1) z.1 v.1), sq_nonneg v.2]
  have nW := (N.bAA hz v).1
  rw [hv] at nW
  have hprod : 0 ≤ N.scale ^ 2 * ada 0 z v v :=
    mul_nonneg (sq_nonneg _) hnonneg
  have hsq : (N.scale * Real.sqrt (ada 0 z v v)) ^ 2 ≤ 4 := by
    rw [mul_pow, Real.sq_sqrt hnonneg]
    nlinarith [N.aiJ]
  nlinarith [mul_nonneg N.iO.le (Real.sqrt_nonneg
    (ada 0 z v v))]
theorem wks
    {z : e8} (hz : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (v : aiK z)
    (hv : oP g N.cO z v v = 1) :
    |N.scale⁻¹ * oP g N.cO z v (0, 1) -
        N.scale * v.2| ≤ 2 * N.epsilon := by
  have h := N.wkq hz v (0, 1)
  have hax : ada 0 z v (0, 1) = v.2 := by
    simp [ada]
  have haa : ada 0 z (0, 1) (0, 1) = 1 := by
    simp [ada]
  rw [hax, haa, Real.sqrt_one, mul_one] at h
  have abK : |N.scale * (N.azh z v (0, 1) - v.2)| ≤
      N.scale * (N.epsilon * Real.sqrt (ada 0 z v v)) := by
    simpa only [abs_mul, abs_of_pos N.iO] using
      mul_le_mul_of_nonneg_left h N.iO.le
  have heq : N.scale * (N.azh z v (0, 1) - v.2) =
      N.scale⁻¹ * oP g N.cO z v (0, 1) -
        N.scale * v.2 := by
    dsimp only [azh]
    field_simp [N.iO.ne']
  rw [heq] at abK
  exact abK.trans (by
    nlinarith [N.wkr hz v hv, N.epsilon_pos])
theorem wkt
    {z : e8} (hz : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    |g.inner (N.cO z)
        (N.scale⁻¹ • mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
          N.cO z (0, 1))
        (N.scale⁻¹ • mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
          N.cO z (0, 1)) - 1| ≤ N.epsilon := by
  have h := N.jB3 hz (0, 1)
  have haa : ada 0 z (0, 1) (0, 1) = 1 := by
    simp [ada]
  rw [haa, mul_one] at h
  simpa only [azh, oP, map_smul,
    smul_apply, smul_eq_mul, pow_two, mul_assoc] using h
omit [Qk M] [Qq M] [T2Space M] [T3Space M] in
private theorem jLx {x : M} (hx : x ∈ N.carrier)
    (v : Qc (𝓡 3) x) :
    mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO (N.dD x)
      (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) N.dD x v) = v := by
  have hh := mfderiv_comp x
    ((N.acz.contMDiffAt
      (N.aJf.mem_nhds (N.aa3 x hx))).mdifferentiableAt
      (by simp))
    ((N.afX.contMDiffAt
      (N.rO.mem_nhds hx)).mdifferentiableAt (by simp))
  have heq : N.cO ∘ N.dD =ᶠ[𝓝 x] id := by
    filter_upwards [N.rO.mem_nhds hx] with y hy
    exact N.aif hy
  rw [heq.mfderiv_eq, mfderiv_id] at hh
  exact (congrArg (fun L => L v) hh).symm
omit [Qk M] [Qq M] [T2Space M] [T3Space M] in
theorem wku {x : M} (hx : x ∈ N.carrier)
    (v : Qc (𝓡 3) x) :
    mvfderiv (𝓡 3) (fun y => (N.dD y).2) x v =
      (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) N.dD x v).2 := by
  have hi := (N.afX.contMDiffAt
    (N.rO.mem_nhds hx)).mdifferentiableAt (by simp)
  change mvfderiv (𝓡 3) (Prod.snd ∘ N.dD) x v = _
  rw [mvfderiv, mfderiv_comp x
    ((contMDiff_snd (n := ∞)).mdifferentiableAt (by simp)) hi, mfderiv_snd]
  rfl
omit [Qk M] [Qq M] [T2Space M] [T3Space M] in
private theorem jLC {x : M} (v : Qc (𝓡 3) x) :
    0 ≤ g.inner x v v := by
  by_cases hv : v = 0
  · simp [hv]
  · exact (g.pos x v hv).le
theorem pgu {x : M} (hx : x ∈ N.carrier)
    (v : Qc (𝓡 3) x) (hv : g.cV x v = 1) :
    |g.inner x v
        (N.scale⁻¹ • mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
          N.cO (N.dD x) (0, 1)) -
      N.scale * mvfderiv (𝓡 3) (fun y => (N.dD y).2) x v| ≤
      2 * N.epsilon := by
  let w := mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) N.dD x v
  have hnorm : g.inner x v v = 1 := by
    have h := congrArg (fun a : ℝ => a ^ 2) hv
    dsimp only [RiemannianMetric.cV] at h
    rwa [Real.sq_sqrt (jLC v), one_pow] at h
  have hw : oP g N.cO (N.dD x) w w = 1 := by
    dsimp only [oP, w]
    rw [N.jLx hx v,
      N.aif hx]
    exact hnorm
  have h := N.wks
    (N.aa3 x hx).2 w hw
  dsimp only [oP, w] at h
  rw [N.jLx hx v,
    N.aif hx] at h
  rw [N.wku hx v]
  simp only [map_smul, smul_eq_mul]
  convert h using 1
  congr 6
theorem wkv {x : M} (hx : x ∈ N.carrier) :
    |(g.cV x
        (N.scale⁻¹ • mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
          N.cO (N.dD x) (0, 1))) ^ 2 - 1| ≤
      N.epsilon := by
  have h := N.wkt (N.aa3 x hx).2
  rw [N.aif hx] at h
  unfold RiemannianMetric.cV
  rw [Real.sq_sqrt (jLC _)]
  exact h
theorem wkl
    {x : M} (hx : x ∈ N.carrier) (v : TangentSpace (𝓡 3) x)
    (hv : g.cV x v = 1) {α β : ℝ} (hα : 0 ≤ α)
    (abx : 1 - β ≤
      N.scale * mvfderiv (𝓡 3) (fun y => (N.dD y).2) x v)
    (fkw : 2 * β + 5 * N.epsilon ≤ α ^ 2) :
    let a : TangentSpace (𝓡 3) x := N.scale⁻¹ •
      mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
        N.cO (N.dD x) (0, 1)
    g.cV x (v - a) ≤ α := by
  let a : TangentSpace (𝓡 3) x := N.scale⁻¹ •
    mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
      N.cO (N.dD x) (0, 1)
  have hvv : g.inner x v v = 1 := by
    have h := congrArg (fun a : ℝ => a ^ 2) hv
    dsimp only [RiemannianMetric.cV] at h
    rwa [Real.sq_sqrt (jLC v), one_pow] at h
  have haa : g.inner x a a ≤ 1 + N.epsilon := by
    have h := N.wkv hx
    change |g.cV x a ^ 2 - 1| ≤ N.epsilon at h
    unfold RiemannianMetric.cV at h
    rw [Real.sq_sqrt (jLC a)] at h
    have hh := (abs_le.mp h).2
    linarith
  have hva : 1 - β - 2 * N.epsilon ≤ g.inner x v a := by
    have h := (abs_le.mp (N.pgu hx v hv)).1
    change -(2 * N.epsilon) ≤ g.inner x v a -
      N.scale * mvfderiv (𝓡 3) (fun y => (N.dD y).2) x v at h
    linarith
  have hsq : g.inner x (v - a) (v - a) ≤ α ^ 2 := by
    simp only [map_sub, sub_apply]
    rw [g.symm x a v]
    nlinarith
  exact (Real.sqrt_le_iff).mpr ⟨hα, hsq⟩
end PoincareMT.d9
end
end
section
open Set
open scoped Manifold ContDiff BigOperators
namespace PoincareMT.Proofs.je
open nD
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
def aNf (lambda : ℝ) (i : Fin 3) : ℝ :=
  if i = 2 then lambda else 1
def aCj (lambda c : ℝ) (p : n6) :
    n6 := (p.1, lambda * p.2 + c)
noncomputable def bDr (lambda : ℝ) :
    n6 →L[ℝ] n6 :=
  (ContinuousLinearMap.fst ℝ E₂ ℝ).prod (lambda • ContinuousLinearMap.snd ℝ E₂ ℝ)
theorem xvN (lambda c : ℝ) (p : n6) :
    Qv (aCj lambda c) (bDr lambda) p := by
  exact hasFDerivAt_fst.prodMk ((hasFDerivAt_snd.const_mul lambda).add_const c)
theorem xvO (lambda : ℝ) (i : Fin 3) :
    bDr lambda (oK i) =
      aNf lambda i • oK i := by
  fin_cases i <;> simp [bDr, aNf, oK]
private theorem lX3 (u : ℝ) (q : aZ)
    (p : n6) (i j : Fin 3) :
    fderiv ℝ (fun y => ab6 u (chartAt E₂ q) y i j) p
      (oK 2) = 0 := by
  let G := fun y => ab6 u (chartAt E₂ q) y i j
  have hG : DifferentiableAt ℝ G p :=
    (a22 u q i j).contDiffAt.differentiableAt (by simp)
  have heq : (fun z : ℝ => G (p.1, z)) = fun _ => G p := by
    funext z
    simp only [G, bS4]
  have w8 : Qv (fun z : ℝ => (p.1, z))
      ((0 : ℝ →L[ℝ] E₂).prod (ContinuousLinearMap.id ℝ ℝ)) p.2 :=
    (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
  have h := hG.hasFDerivAt.comp p.2 w8
  have hh := h.fderiv
  simp only [Function.comp_def] at hh
  rw [heq] at hh
  simp only [fderiv_const_apply] at hh
  have hvalue := congrArg (fun L => L 1) hh
  simpa only [zero_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
    oK, Matrix.cons_val, Fin.reduceFinMk] using hvalue.symm
theorem jTG (u : ℝ) (q : aZ)
    (p : n6) (a b d : Fin 3)
    (h : a = 2 ∨ b = 2 ∨ d = 2) :
    akc u (chartAt E₂ q) p a b d = 0 := by
  have hrow (i : Fin 3) : (fun y => ab6 u (chartAt E₂ q) y 2 i) =
      fun _ => if i = 2 then (1 : ℝ) else 0 := by
    funext y
    rw [ewj]
    fin_cases i <;> simp [Matrix.diagonal]
  have hcol (i : Fin 3) : (fun y => ab6 u (chartAt E₂ q) y i 2) =
      fun _ => if i = 2 then (1 : ℝ) else 0 := by
    funext y
    rw [ewj]
    fin_cases i <;> simp [Matrix.diagonal]
  rcases h with rfl | rfl | rfl
  · unfold akc
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j = 2
    · subst j
      rw [hcol, hcol, lX3]
      simp
    · have hinv : (ab6 u (chartAt E₂ q) p)⁻¹ 2 j = 0 := by
        rw [ewj, Matrix.inv_diagonal]
        exact Matrix.diagonal_apply_ne _ (Ne.symm hj)
      rw [hinv, zero_mul]
  · unfold akc
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro j _
    rw [lX3, hrow, hrow]
    simp
  · unfold akc
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro j _
    rw [hrow, hcol, lX3]
    simp
theorem xvP (lambda c u : ℝ)
    (q : aZ) (p : n6) (a b d : Fin 3) :
    akc u (chartAt E₂ q) (aCj lambda c p) a b d =
      akc u (chartAt E₂ q) p a b d := by
  have heq : aCj lambda c p = p + (0, lambda * p.2 + c - p.2) := by
    ext <;> simp [aCj]
  rw [heq, fTl]
end PoincareMT.Proofs.je
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.je
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem xMd
    {g : RiemannianMetric n M} {gamma : ℝ → M} {S : Set ℝ}
    (kN : g.og gamma S) {t : ℝ} (ht : t ∈ S) :
    Qp (𝓘(ℝ, ℝ)) (𝓡 n) ∞ gamma t := by
  obtain ⟨p, q, w, hlocal⟩ := kN t ht
  obtain ⟨a, b, _htab, biR, hab⟩ := exists_Icc_mem_subset_of_mem_nhds hlocal
  let B := g.c7 (extChartAt (𝓡 n) p).symm
  let U := (extChartAt (𝓡 n) p).target ×ˢ (univ : Set (Qa ℝ (Fin n)))
  have aaL : Qw ℝ ∞
      (fun z : ℝ × (Qa ℝ (Fin n) × Qa ℝ (Fin n)) =>
        aMY B z.2) (Icc a b ×ˢ U) := by
    intro z hz
    have exz : z.2.1 ∈ (extChartAt (𝓡 n) p).target := hz.2.1
    have hB : Qh ℝ ∞ B z.2.1 :=
      (g.apf p z.2.1 exz).contDiffAt
        ((isOpen_extChartAt_target (I := 𝓡 n) p).mem_nhds exz)
    exact ((eog hB
      (g.aDh p exz)).comp z contDiffAt_snd).contDiffWithinAt
  have zW (s : ℝ) (hs : s ∈ Icc a b) :
      HasDerivWithinAt (fun s => (q s, w s))
        (aMY B (q s, w s)) (Icc a b) s := by
    exact ((hab hs).2.2.1.prodMk (hab hs).2.2.2).hasDerivWithinAt
  have hmem : MapsTo (fun s => (q s, w s)) (Icc a b) U :=
    fun s hs => ⟨(hab hs).2.1, mem_univ _⟩
  have gIw := ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt (n := ⊤)
    (f := fun _ z => aMY B z) aaL zW hmem
  have aak : Qf (𝓘(ℝ, ℝ)) (𝓡 n) ∞
      (fun s => (extChartAt (𝓡 n) p).symm (q s)) (Icc a b) :=
    (contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) p).comp
      (contMDiffOn_iff_contDiffOn.mpr gIw.fst) (fun s hs => (hab hs).2.1)
  exact (aak.contMDiffAt biR).congr_of_eventuallyEq
    (hlocal.mono fun s hs => hs.1)
theorem xL9
    {g : RiemannianMetric n M} {gamma : ℝ → M} {S : Set ℝ}
    (kN : g.og gamma S) :
    Qf (𝓘(ℝ, ℝ)) (𝓡 n) ∞ gamma S :=
  fun _ ht => (xMd kN ht).contMDiffWithinAt
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Bilin" => E →L[ℝ] E →L[ℝ] ℝ
private noncomputable local instance afdO :
    Qj (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance afdP : Qs ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
private noncomputable local instance afdQ :
    Qj Bilin :=
  ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance afdR : Qs ℝ Bilin :=
  ContinuousLinearMap.toNormedSpace
theorem xpg
    {M : ℕ → Type u} [∀ k, Qb (M k)]
    [∀ k, Qd E (M k)] [∀ k, Qe (𝓡 3) ∞ (M k)]
    {X : Type v} [Qb X] [Qd E X] [Qe (𝓡 3) ∞ X]
    (tau : ℕ → ℝ) (kB : ∀ k, 0 < tau k)
    (F : ∀ k, bY 3 (M k) (Icc (-tau k) 0))
    (g : RiemannianMetric 3 X)
    (U : ℕ → Set X) (hU : ∀ k, IsOpen (U k)) (hmono : Monotone U)
    (hcover : (⋃ k, U k) = univ)
    (phi : ∀ k, PartialDiffeomorph (𝓡 3) (𝓡 3) X (M k) ∞)
    (hsource : ∀ k, (phi k).source = U k)
    (c : ℕ → PartialDiffeomorph (𝓡 3) (𝓡 3) X E ∞)
    (nQ : ∀ i m K, Qi K → K ⊆ (c i).target → TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ m
        (((F k).metric 0).c7 (phi k ∘ (c i).symm)))
      (iteratedFDeriv ℝ m (g.c7 (c i).symm)) atTop K) :
    ∃ s : ℕ → ℝ, (∀ k, s k ∈ Ioo (-tau k) 0) ∧ Tendsto s atTop (𝓝 0) ∧
      ∀ i m K, Qi K → K ⊆ (c i).target → TendstoUniformlyOn
        (fun k => iteratedFDeriv ℝ m
          (((F k).metric (s k)).c7 (phi k ∘ (c i).symm)))
        (iteratedFDeriv ℝ m (g.c7 (c i).symm)) atTop K := by
  classical
  choose K hK aWm _hKmono aV7 using fun i =>
    pFJ (c i).open_target
  let chart (n : ℕ) := (Nat.unpair n).1
  let buffer (n : ℕ) := (Nat.unpair (Nat.unpair n).2).1
  let order (n : ℕ) := (Nat.unpair (Nat.unpair n).2).2
  let tests (n : ℕ) : Set E := K (chart n) (buffer n)
  let Y (n : ℕ) := ContinuousMultilinearMap ℝ (fun _ : Fin (order n) => E) Bilin
  let d (k n : ℕ) := (phi k).symm.trans (c (chart n))
  let Available (k n : ℕ) : Prop := tests n ⊆ (d k n).target
  let f (k n : ℕ) (s : ℝ) (x : E) : Y n := iteratedFDeriv ℝ (order n)
    (((F k).metric s).c7 (phi k ∘ (c (chart n)).symm)) x
  let limit (n : ℕ) (x : E) : Y n := iteratedFDeriv ℝ (order n)
    (g.c7 (c (chart n)).symm) x
  have lWq (n : ℕ) : ∀ᶠ k in atTop, Available k n :=
    (gHk U hU hmono hcover phi hsource (c (chart n))
      (hK (chart n) (buffer n)) (aWm (chart n) (buffer n))).2
  have abE (n : ℕ) : TendstoUniformlyOn (fun k => f k n 0) (limit n) atTop (tests n) :=
    nQ (chart n) (order n) _ (hK (chart n) (buffer n)) (aWm (chart n) (buffer n))
  have hmod (k n : ℕ) (ewX : Available k n) (rho : ℝ) (jD : 0 < rho) :
      ∃ delta : ℝ, 0 < delta ∧ ∀ s ∈ Icc (-tau k) 0, |s| < delta →
        ∀ x ∈ tests n, dist (f k n s x) (f k n 0 x) < rho := by
    obtain ⟨delta, hdelta, htime⟩ := xpA
      (neg_neg_of_pos (kB k)) (F k) (d k n).open_target (d k n).symm
      (d k n).contMDiffOn_invFun (hK (chart n) (buffer n)) ewX (order n) jD
    refine ⟨delta, hdelta, ?_⟩
    intro s hs cQ x hx
    have hzero : (0 : ℝ) ∈ Icc (-tau k) 0 := ⟨by linarith [kB k], le_rfl⟩
    have h := htime s hs 0 hzero (by simpa only [sub_zero] using cQ)
      x hx (order n) le_rfl
    have he := (d k n).contMDiffOn_invFun.contMDiffAt
      ((d k n).open_target.mem_nhds (ewX hx))
    have hnew := ((F k).metric s).aii he
    have hold := ((F k).metric 0).aii he
    change ContDiffAt ℝ ∞ (((F k).metric s).c7 (d k n).symm) x at hnew
    change ContDiffAt ℝ ∞ (((F k).metric 0).c7 (d k n).symm) x at hold
    change ‖iteratedFDeriv ℝ (order n)
      (((F k).metric s).c7 (d k n).symm -
        ((F k).metric 0).c7 (d k n).symm) x‖ < rho at h
    rw [iteratedFDeriv_sub_apply (i := order n) (hnew.of_le (by exact_mod_cast le_top))
      (hold.of_le (by exact_mod_cast le_top))] at h
    exact (show dist (f k n s x) (f k n 0 x) =
      ‖iteratedFDeriv ℝ (order n) (((F k).metric s).c7 (d k n).symm) x -
        iteratedFDeriv ℝ (order n) (((F k).metric 0).c7 (d k n).symm) x‖
        from dist_eq_norm _ _).symm ▸ h
  obtain ⟨s, hs, c2H, hrows⟩ := xpP
    tests tau kB Available lWq f limit abE hmod
  refine ⟨s, hs, c2H, ?_⟩
  intro i m A hA bzP
  obtain ⟨j, hj⟩ := aV7 i A hA bzP
  have hrow := hrows (Nat.pair i (Nat.pair j m))
  dsimp (config := { instances := true }) only [f, limit, tests, Y] at hrow
  rw [show order (Nat.pair i (Nat.pair j m)) = m by simp [order],
    show chart (Nat.pair i (Nat.pair j m)) = i by simp [chart],
    show buffer (Nat.pair i (Nat.pair j m)) = j by simp [buffer]] at hrow
  have kL : TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ m
        (((F k).metric (s k)).c7 (phi k ∘ (c i).symm)))
      (iteratedFDeriv ℝ m (g.c7 (c i).symm)) atTop (K i j) := by
    exact hrow
  exact kL.mono hj
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.alE.bnc
variable {F : kW.{u}} {W : al9 F}
def jXj (A : c0H (slice W) (metric W) W.interval) : Prop :=
  ∀ a b : ℝ, ∀ hab : a < b, ∀ hJ : Icc a b ⊆ F.vO,
    ∀ hfree : Disjoint F.lG (Ioc a b),
    ∀ s t : ℝ, ∀ hs : s ∈ Icc a b, ∀ ht : t ∈ Icc a b,
    ∀ hs' : s ∈ A.interval, ∀ ht' : t ∈ A.interval,
    ∀ x : A.carrier.carrier,
      (F.am3 a b hab hJ hfree).transport ⟨s, hs⟩ ⟨t, ht⟩
        (forward W s (A.forward s hs' x)) = forward W t (A.forward t ht' x)
theorem yay
    (A B : c0H (slice W) (metric W) W.interval)
    (hA : jXj A) (hB : jXj B)
    (hfree : Disjoint F.lG (A.interval ∩ B.interval))
    (t : ℝ) (htA : t ∈ A.interval) (htB : t ∈ B.interval)
    (x : A.carrier.carrier) (y : B.carrier.carrier)
    (hxy : A.forward t htA x = B.forward t htB y)
    (s : ℝ) (hsA : s ∈ A.interval) (hsB : s ∈ B.interval) :
    A.forward s hsA x = B.forward s hsB y := by
  by_cases hst : s = t
  · subst s
    exact hxy
  have hab : min s t < max s t := min_lt_max.mpr hst
  have fe2 : Icc (min s t) (max s t) ⊆ A.interval := by
    simpa only [Icc_min_max] using
      A.flow.interval.uIcc_subset hsA htA
  have gvn : Icc (min s t) (max s t) ⊆ B.interval := by
    simpa only [Icc_min_max] using
      B.flow.interval.uIcc_subset hsB htB
  have hAW : A.interval ⊆ W.interval := by
    obtain ⟨U, _, hU⟩ := A.bi9
    rw [hU]
    exact inter_subset_left
  have hJ := (fe2.trans hAW).trans W.afN
  have hreg : Disjoint F.lG (Ioc (min s t) (max s t)) := by
    apply hfree.mono_right
    intro r hr
    exact ⟨fe2 ⟨hr.1.le, hr.2⟩, gvn ⟨hr.1.le, hr.2⟩⟩
  have hts : t ∈ Icc (min s t) (max s t) := ⟨min_le_right _ _, le_max_right _ _⟩
  have hss : s ∈ Icc (min s t) (max s t) := ⟨min_le_left _ _, le_max_left _ _⟩
  apply (az5 W s).injective
  rw [← hA _ _ hab hJ hreg t s hts hss htA hsA x,
    ← hB _ _ hab hJ hreg t s hts hss htB hsB y, hxy]
end PoincareMT.alE.bnc
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Topology
universe u
namespace PoincareMT.alE.bnc
theorem pVx {J : Set ℝ} (hJ : J.OrdConnected) (hne : J.Nontrivial)
    {t a b : ℝ} (ht : t ∈ J) (ha : a < t) (hb : t < b) :
    (J ∩ Ioo a b).Nontrivial := by
  obtain ⟨s, hs, hst⟩ := hne.exists_ne t
  rcases lt_or_gt_of_ne hst with hst | hts
  · let r := (max s a + t) / 2
    have hr : max s a < r ∧ r < t := by
      dsimp [r]
      have hmax := max_lt hst ha
      constructor <;> linarith
    exact ⟨r, ⟨hJ.out hs ht ⟨(le_max_left _ _).trans hr.1.le, hr.2.le⟩,
      (le_max_right _ _).trans_lt hr.1, hr.2.trans hb⟩,
      t, ⟨ht, ha, hb⟩, hr.2.ne⟩
  · let r := (t + min s b) / 2
    have hr : t < r ∧ r < min s b := by
      dsimp [r]
      have hmin := lt_min hts hb
      constructor <;> linarith
    exact ⟨t, ⟨ht, ha, hb⟩,
      r, ⟨hJ.out ht hs ⟨hr.1.le, hr.2.le.trans (min_le_left _ _)⟩,
      ha.trans hr.1, hr.2.trans_le (min_le_right _ _)⟩, hr.1.ne⟩
private theorem ybj {J : Set ℝ} (hJ : J.OrdConnected)
    {t l : ℝ} (ht : t ∈ J) (hl : l < t) :
    ∃ a ∈ J, l < a ∧ a ≤ t ∧ (a < t ∨ ∀ s ∈ J, t ≤ s) := by
  by_cases h : ∃ s ∈ J, s < t
  · obtain ⟨s, hs, hst⟩ := h
    let a := (max l s + t) / 2
    have ha : max l s < a ∧ a < t := by
      dsimp [a]
      have hm := max_lt hl hst
      constructor <;> linarith
    exact ⟨a, hJ.out hs ht ⟨(le_max_right _ _).trans ha.1.le, ha.2.le⟩,
      (le_max_left _ _).trans_lt ha.1, ha.2.le, Or.inl ha.2⟩
  · refine ⟨t, ht, hl, le_rfl, Or.inr ?_⟩
    intro s hs
    exact le_of_not_gt (fun hst => h ⟨s, hs, hst⟩)
private theorem ybk {J : Set ℝ} (hJ : J.OrdConnected)
    {t r : ℝ} (ht : t ∈ J) (hr : t < r) :
    ∃ b ∈ J, b < r ∧ t ≤ b ∧ (t < b ∨ ∀ s ∈ J, s ≤ t) := by
  by_cases h : ∃ s ∈ J, t < s
  · obtain ⟨s, hs, hts⟩ := h
    let b := (t + min r s) / 2
    have hb : t < b ∧ b < min r s := by
      dsimp [b]
      have hm := lt_min hr hts
      constructor <;> linarith
    exact ⟨b, hJ.out ht hs ⟨hb.1.le, hb.2.le.trans (min_le_right _ _)⟩,
      hb.2.trans_le (min_le_left _ _), hb.1.le, Or.inl hb.1⟩
  · refine ⟨t, ht, hr, le_rfl, Or.inr ?_⟩
    intro s hs
    exact le_of_not_gt (fun hts => h ⟨s, hs, hts⟩)
variable {F : kW.{u}} (W : al9 F)
theorem ybl {t : ℝ} (hT : t ∉ F.lG) :
    ∃ l r : ℝ, l < t ∧ t < r ∧
      Disjoint F.lG (W.interval ∩ Ioo l r) := by
  have ht : t ∈ (F.lG ∩ W.interval)ᶜ := fun h => hT h.1
  obtain ⟨l, r, hlt, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (W.eTg.isClosed.isOpen_compl.mem_nhds ht)
  refine ⟨l, r, hlt.1, hlt.2, disjoint_left.mpr ?_⟩
  intro s hs hJ
  exact hsub hJ.2 ⟨hs, hJ.1⟩
theorem ybm {t : ℝ} (ht : t ∈ W.interval)
    (hT : t ∉ F.lG) :
    ∃ a b : ℝ, a < b ∧ Icc a b ⊆ W.interval ∧
      Disjoint F.lG (Icc a b) ∧
      ∃ c d : ℝ, c < t ∧ t < d ∧ W.interval ∩ Ioo c d ⊆ Icc a b := by
  obtain ⟨l, r, hlt, htr, hfree⟩ := ybl W hT
  obtain ⟨a, ha, hla, hat, hleft⟩ := ybj W.aJd ht hlt
  obtain ⟨b, hb, hbr, htb, hright⟩ := ybk W.aJd ht htr
  have hab : a < b := by
    rcases hleft with hleft | hleft
    · exact hleft.trans_le htb
    rcases hright with hright | hright
    · exact hat.trans_lt hright
    obtain ⟨s, hs, hst⟩ := W.cAw.exists_ne t
    exact (hst (le_antisymm (hright s hs) (hleft s hs))).elim
  have hsub : Icc a b ⊆ W.interval := W.aJd.out ha hb
  refine ⟨a, b, hab, hsub, hfree.mono_right ?_, ?_⟩
  · intro s hs
    exact ⟨hsub hs, hla.trans_le hs.1, hs.2.trans_lt hbr⟩
  · rcases hleft with hleft | hleft
    · rcases hright with hright | hright
      · exact ⟨a, b, hleft, hright, fun _ hs => ⟨hs.2.1.le, hs.2.2.le⟩⟩
      · exact ⟨a, t + 1, hleft, by linarith,
          fun s hs => ⟨hs.2.1.le, (hright s hs.1).trans htb⟩⟩
    · rcases hright with hright | hright
      · exact ⟨t - 1, b, by linarith, hright,
          fun s hs => ⟨hat.trans (hleft s hs.1), hs.2.2.le⟩⟩
      · exact ⟨t - 1, t + 1, by linarith, by linarith,
          fun s hs => ⟨hat.trans (hleft s hs.1), (hright s hs.1).trans htb⟩⟩
structure c3g where
  lower : ℝ
  upper : ℝ
  left : ℝ
  right : ℝ
  ordered : lower < upper
  jXp : Icc lower upper ⊆ W.interval
  dD8 : Disjoint F.lG (Icc lower upper)
  adn : W.interval ∩ Ioo left right ⊆ Icc lower upper
  cAw : (W.interval ∩ Ioo left right).Nontrivial
variable {W}
def c3g.interval (A : c3g W) : Set ℝ :=
  W.interval ∩ Ioo A.left A.right
theorem c3g.aJd (A : c3g W) :
    A.interval.OrdConnected := W.aJd.inter ordConnected_Ioo
theorem c3g.afN (A : c3g W) :
    A.interval ⊆ W.interval := inter_subset_left
theorem c3g.regular (A : c3g W) {t : ℝ}
    (ht : t ∈ A.interval) : t ∉ F.lG :=
  fun hT => disjoint_left.mp A.dD8 hT (A.adn ht)
variable (W)
theorem ybh {t : ℝ} (ht : t ∈ W.interval)
    (hT : t ∉ F.lG) : ∃ A : c3g W, t ∈ A.interval := by
  obtain ⟨a, b, hab, hsub, hfree, c, d, hct, htd, agg⟩ :=
    ybm W ht hT
  exact ⟨⟨a, b, c, d, hab, hsub, hfree, agg,
    pVx W.aJd W.cAw ht hct htd⟩,
    ht, hct, htd⟩
end PoincareMT.alE.bnc
end
section
noncomputable section
open Set Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.alE.bnc.Cylinders
variable {F : kW.{u}} (W : al9 F)
  {C : l5.{u}} {origin scale : ℝ} {J : Set ℝ} {U : Set C.carrier}
  (e : rJ F C origin scale J U)
  (htime : ∀ s ∈ J, origin + s / scale ∈ W.interval)
def cb9 (s : ℝ) (hs : s ∈ J) : C.carrier → (slice W (origin + s / scale)).carrier :=
  inverse W (origin + s / scale) (htime s hs) ∘ e.forward s hs
def gJM (s : ℝ) (hs : s ∈ J) : (slice W (origin + s / scale)).carrier → C.carrier :=
  e.inverse s hs ∘ forward W (origin + s / scale)
variable (anG : ∀ s hs, e.forward s hs '' U ⊆ aUP F (origin + s / scale))
include anG
theorem fZL (s : ℝ) (hs : s ∈ J) (x : C.carrier) (hx : x ∈ U) :
    forward W (origin + s / scale) (cb9 W e htime s hs x) = e.forward s hs x := by
  apply z7 W (origin + s / scale) (htime s hs)
  rw [b2n W _ (htime s hs)]
  exact anG s hs ⟨x, hx, rfl⟩
theorem l7g (s : ℝ) (hs : s ∈ J) :
    Qf (𝓡 3) (𝓡 3) ∞ (cb9 W e htime s hs) U := by
  apply (yF W (origin + s / scale) (htime s hs)).comp (e.aa6 s hs)
  intro x hx
  rw [b2n W _ (htime s hs)]
  exact anG s hs ⟨x, hx, rfl⟩
theorem pVE (s : ℝ) (hs : s ∈ J) :
    Qf (𝓡 3) (𝓡 3) ∞ (gJM W e s hs)
      (cb9 W e htime s hs '' U) := by
  apply (e.yF s hs).comp (aa6 W (origin + s / scale)).contMDiffOn
  rintro _ ⟨x, hx, rfl⟩
  change forward W (origin + s / scale) (cb9 W e htime s hs x) ∈ e.forward s hs '' U
  rw [fZL W e htime anG s hs x hx]
  exact mem_image_of_mem _ hx
theorem jXo (s : ℝ) (hs : s ∈ J) :
    LeftInvOn (gJM W e s hs) (cb9 W e htime s hs) U := by
  intro x hx
  change e.inverse s hs (forward W _ (cb9 W e htime s hs x)) = x
  rw [fZL W e htime anG s hs x hx]
  exact e.tA s hs hx
theorem pVF (s : ℝ) (hs : s ∈ J) :
    LeftInvOn (cb9 W e htime s hs) (gJM W e s hs)
      (cb9 W e htime s hs '' U) := by
  rintro _ ⟨x, hx, rfl⟩
  rw [jXo W e htime anG s hs hx]
theorem ybf (s : ℝ) (hs : s ∈ J) :
    IsEmbedding (fun x : U => cb9 W e htime s hs x.val) := by
  have hinv (y : cb9 W e htime s hs '' U) : gJM W e s hs y.val ∈ U := by
    obtain ⟨x, hx, hxy⟩ := y.property
    rw [← hxy, jXo W e htime anG s hs hx]
    exact hx
  let H : U ≃ₜ (cb9 W e htime s hs '' U) :=
    { toFun := fun x => ⟨cb9 W e htime s hs x.val, ⟨x.val, x.property, rfl⟩⟩
      invFun := fun y => ⟨gJM W e s hs y.val, hinv y⟩
      left_inv := by
        intro x
        apply Subtype.ext
        exact jXo W e htime anG s hs x.property
      right_inv := by
        intro y
        apply Subtype.ext
        exact pVF W e htime anG s hs y.property
      continuous_toFun :=
        (l7g W e htime anG s hs).continuousOn.domRestrict.subtype_mk
          (fun x => ⟨x.val, x.property, rfl⟩)
      continuous_invFun :=
        (pVE W e htime anG s hs).continuousOn.domRestrict.subtype_mk hinv }
  exact IsEmbedding.subtypeVal.comp H.isEmbedding
theorem yba (hU : IsOpen U) (s : ℝ) (hs : s ∈ J)
    (x : C.carrier) (hx : x ∈ U) (v w : Qc (𝓡 3) x) :
    scale * (metric W (origin + s / scale)).inner (cb9 W e htime s hs x)
      (mfderiv (𝓡 3) (𝓡 3) (cb9 W e htime s hs) x v)
      (mfderiv (𝓡 3) (𝓡 3) (cb9 W e htime s hs) x w) =
        e.abL s hs x v w := by
  have iJ : (forward W (origin + s / scale) ∘ cb9 W e htime s hs) =ᶠ[nhds x]
      e.forward s hs :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds hx)
      (fZL W e htime anG s hs)
  have hder := iJ.mfderiv_eq (I := 𝓡 3) (I' := 𝓡 3)
  have hf := ((l7g W e htime anG s hs) x hx).contMDiffAt
    (hU.mem_nhds hx)
  have hg := (aa6 W (origin + s / scale)).mdifferentiable (by simp)
  change scale * _ = scale * _
  congr 1
  rw [← amg W (origin + s / scale)]
  rw [← mfderiv_comp_apply x (hg _) (hf.mdifferentiableAt (by simp)) v,
    ← mfderiv_comp_apply x (hg _) (hf.mdifferentiableAt (by simp)) w,
    hder, fZL W e htime anG s hs x hx]
  rfl
end PoincareMT.alE.bnc.Cylinders
end
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.aG8
variable {F : kW.{u}} {G : uO.{u}}
  (h : aG8 G F) (W : al9 F)
  (dq8 : G.interval = W.interval)
  {C : l5.{u}} {origin scale : ℝ}
  {J : Set ℝ} {U : Set C.carrier}
  (e : abI G C origin scale J U) (hJ : J.OrdConnected)
  (htime : ∀ s ∈ J, origin + s / scale ∈ G.interval)
include W dq8 hJ
theorem jXq (s : ℝ) (hs : s ∈ J)
    (hT : origin + s / scale ∈ F.lG)
    [Nonempty (F.slice (origin + s / scale)).carrier]
    (t : ℝ) (ht : t ∈ J)
    (ht' : origin + t / scale ∈
      Ico (F.event (origin + s / scale) hT).kQ (origin + s / scale))
    (x : C.carrier) (hx : x ∈ U) :
    let E := F.event (origin + s / scale) hT
    let z := (E.abr ⟨origin + t / scale, ht'⟩).symm
      (h.forward (origin + t / scale) (htime t ht) (e.forward t ht x))
    z ∈ interior E.acu ∧
      E.abT.map z = h.forward (origin + s / scale) (htime s hs) (e.forward s hs x) := by
  let E := F.event (origin + s / scale) hT
  have hts : t < s := (div_lt_div_iff_of_pos_right e.iO).mp
    (by linarith [ht'.2])
  obtain ⟨c, z, δ, hδ, hlocal⟩ := e.aAZ s hs x hx
  obtain ⟨hsc, ybg⟩ := hlocal s hs (by simpa using hδ)
  obtain ⟨r, nW, hrs⟩ := exists_between (show max t (s - δ) < s from
    max_lt hts (by linarith))
  have htr : t < r := (le_max_left _ _).trans_lt nW
  have hδr : |r - s| < δ := by
    rw [abs_of_neg (sub_neg.mpr hrs)]
    have := (le_max_right t (s - δ)).trans_lt nW
    linarith
  have hrJ : r ∈ J := hJ.out ht hs ⟨htr.le, hrs.le⟩
  obtain ⟨hrc, pVK⟩ := hlocal r hrJ hδr
  have fZM : origin + t / scale < origin + r / scale := by
    linarith [(div_lt_div_iff_of_pos_right e.iO).mpr htr]
  have pVL : origin + r / scale < origin + s / scale := by
    linarith [(div_lt_div_iff_of_pos_right e.iO).mpr hrs]
  have fox : origin + r / scale ∈ Ico E.kQ (origin + s / scale) :=
    ⟨ht'.1.trans fZM.le, pVL⟩
  have hTW : origin + s / scale ∈ W.interval := dq8 ▸ htime s hs
  have pVM : Icc (origin + t / scale) (origin + r / scale) ⊆ F.vO :=
    F.aJc.out (h.afN (htime t ht)) (h.afN (htime r hrJ))
  have hfree : Disjoint F.lG
      (Ioc (origin + t / scale) (origin + r / scale)) := by
    apply (alE.bnc.yaC W hT hTW).mono_right
    intro q hq
    exact ⟨ht'.1.trans_lt hq.1, hq.2.trans_lt pVL⟩
  have abC := h.iAp e hJ htime
    (origin + t / scale) (origin + r / scale) fZM pVM hfree
    t ht r hrJ ⟨le_rfl, fZM.le⟩ ⟨fZM.le, le_rfl⟩ x hx
  have jU :
      (E.abr ⟨origin + t / scale, ht'⟩).symm
        (h.forward (origin + t / scale) (htime t ht) (e.forward t ht x)) =
      (E.abr ⟨origin + r / scale, fox⟩).symm
        (h.forward (origin + r / scale) (htime r hrJ) (e.forward r hrJ x)) := by
    have ae3 := F.cH5 (origin + s / scale) hT
      (origin + t / scale) (origin + r / scale) fZM pVM hfree
      (origin + t / scale) (origin + r / scale)
      ⟨le_rfl, fZM.le⟩ ⟨fZM.le, le_rfl⟩ ht' fox
      ((E.abr ⟨origin + t / scale, ht'⟩).symm
        (h.forward (origin + t / scale) (htime t ht) (e.forward t ht x)))
    rw [Diffeomorph.apply_symm_apply] at ae3
    have heq := congrArg (E.abr ⟨origin + r / scale, fox⟩).symm
      (ae3.symm.trans abC)
    simpa only [E, Diffeomorph.symm_apply_apply] using heq
  have hret := h.aVR c (origin + s / scale) hsc hT
    (origin + r / scale) hrc fox z
  have hmap := h.aY5 c (origin + s / scale) hsc hT
    (origin + r / scale) hrc fox z
  rw [← pVK] at hret
  rw [← pVK, ← ybg] at hmap
  change _ ∈ interior E.acu ∧ E.abT.map _ = _
  rw [jU]
  exact ⟨hret, hmap⟩
variable (dl6 : ∀ t ht, range (h.forward t ht) = aUP F t)
include dl6
def toSurgeryCylinder : rJ F C origin scale J U := by
  refine {
    iO := e.iO
    aJd := hJ
    afN := ?_
    forward := fun s hs => h.forward (origin + s / scale) (htime s hs) ∘ e.forward s hs
    inverse := fun s hs => e.inverse s hs ∘ h.inverse (origin + s / scale) (htime s hs)
    aa6 := fun s hs =>
      (h.aa6 _ _).comp_contMDiffOn (e.aa6 s hs)
    yF := ?_
    tA := ?_
    z7 := ?_
    aNd := ?_
    bcA := ?_
    aVR := ?_
    aY5 := ?_ }
  · rintro _ ⟨s, hs, rfl⟩
    exact h.afN (htime s hs)
  · intro s hs
    apply (e.yF s hs).comp
      ((h.yF _ _).mono ?_) ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact mem_range_self _
    · rintro _ ⟨x, hx, rfl⟩
      change h.inverse (origin + s / scale) (htime s hs)
        (h.forward (origin + s / scale) (htime s hs) (e.forward s hs x)) ∈ e.forward s hs '' U
      rw [h.tA]
      exact mem_image_of_mem _ hx
  · intro s hs x hx
    dsimp only [Function.comp_apply]
    rw [h.tA, e.tA s hs hx]
  · intro s hs y hy
    obtain ⟨x, hx, rfl⟩ := hy
    dsimp only [Function.comp_apply]
    rw [h.tA, e.tA s hs hx]
  · intro a b hab b5V hfree s hs t ht hs' ht' x hx
    exact h.iAp e hJ htime a b hab b5V hfree
      s hs t ht hs' ht' x hx
  · intro s hs hT _ _
    rintro _ ⟨x, hx, rfl⟩
    have hrange : h.forward (origin + s / scale) (htime s hs) (e.forward s hs x) ∈
        aUP F (origin + s / scale) :=
      dl6 _ _ ▸ mem_range_self _
    exact hrange hT
  · intro s hs hT _ t ht ht' x hx
    exact (h.jXq W dq8 e hJ htime s hs hT t ht ht' x hx).1
  · intro s hs hT _ t ht ht' x hx
    exact (h.jXq W dq8 e hJ htime s hs hT t ht ht' x hx).2
@[simp] theorem toSurgeryCylinder_forward (s : ℝ) (hs : s ∈ J) (x : C.carrier) :
    (h.toSurgeryCylinder W dq8 e hJ htime dl6).forward s hs x =
      h.forward (origin + s / scale) (htime s hs) (e.forward s hs x) := rfl
theorem toSurgeryCylinder_pullbackInner (hU : IsOpen U)
    (s : ℝ) (hs : s ∈ J) (x : C.carrier) (hx : x ∈ U)
    (v w : Qc (𝓡 3) x) :
    (h.toSurgeryCylinder W dq8 e hJ htime dl6).abL s hs x v w =
      e.abL s hs x v w := by
  have he := ((e.aa6 s hs).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt
    (by simp)
  have hh := (h.aa6 (origin + s / scale) (htime s hs)).mdifferentiable
    (by simp) (e.forward s hs x)
  change scale * (F.metric (origin + s / scale)).inner _
    (mfderiv (𝓡 3) (𝓡 3) (h.forward _ _ ∘ e.forward s hs) x v)
    (mfderiv (𝓡 3) (𝓡 3) (h.forward _ _ ∘ e.forward s hs) x w) = _
  rw [mfderiv_comp x hh he]
  exact congrArg (scale * ·) (h.amg (origin + s / scale) (htime s hs)
    (e.forward s hs x) (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs) x v)
      (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs) x w))
theorem ecm (hU : IsOpen U) :
    ∃ d : rJ F C origin scale J U,
      (∀ s hs x, x ∈ U → d.forward s hs x =
        h.forward (origin + s / scale) (htime s hs) (e.forward s hs x)) ∧
      (∀ s hs x, x ∈ U → ∀ v w : Qc (𝓡 3) x,
        d.abL s hs x v w = e.abL s hs x v w) := by
  refine ⟨h.toSurgeryCylinder W dq8 e hJ htime dl6, ?_, ?_⟩
  · intro s hs x _
    rfl
  · intro s hs x hx v w
    exact h.toSurgeryCylinder_pullbackInner W dq8 e hJ htime dl6 hU s hs x hx v w
end PoincareMT.aG8
end
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.alE.bnc.brq
variable {F : kW.{u}} {W : al9 F} {T : ℝ}
    (hT : T ∈ F.lG) [Nonempty (F.slice T).carrier]
abbrev carrier : l5.{u} :=
  (F.slice (F.event T hT).kQ).bUd
    (ak4.c3f (U := (F.event T hT).acu))
def pre (t : Ico (F.event T hT).kQ T) (htW : t.val ∈ W.interval)
    (htS : t.val ∉ F.lG) : (carrier hT).carrier → (slice W t.val).carrier :=
  fun x => ⟨(F.event T hT).abr t x.val, htW, by
    rw [eb9 F t.val htS]
    exact mem_univ _⟩
@[simp] theorem aflk (t : Ico (F.event T hT).kQ T)
    (htW : t.val ∈ W.interval) (htS : t.val ∉ F.lG)
    (x : (carrier hT).carrier) :
    forward W t.val (pre hT t htW htS x) = (F.event T hT).abr t x.val := rfl
theorem pVz (t : Ico (F.event T hT).kQ T)
    (htW : t.val ∈ W.interval) (htS : t.val ∉ F.lG) :
    Qo (𝓡 3) (𝓡 3) ∞ (pre hT t htW htS) :=
  (ContMDiff.subtypeVal_comp_iff (cTJ W t.val) _).mp
    (((F.event T hT).abr t).contMDiff.comp contMDiff_subtype_val)
theorem yaH (t : Ico (F.event T hT).kQ T)
    (htW : t.val ∈ W.interval) (htS : t.val ∉ F.lG) :
    Topology.IsOpenEmbedding (pre hT t htW htS) := by
  apply Topology.IsOpenEmbedding.of_comp _ (az5 W t.val)
  exact ((F.event T hT).abr t).toHomeomorph.isOpenEmbedding.comp
    isOpen_interior.isOpenEmbedding_subtypeVal
theorem bhk (t : Ico (F.event T hT).kQ T)
    (htW : t.val ∈ W.interval) (htS : t.val ∉ F.lG)
    (x : (carrier hT).carrier) (v w : Qc (𝓡 3) x) :
    (metric W t.val).inner (pre hT t htW htS x)
      (mfderiv (𝓡 3) (𝓡 3) (pre hT t htW htS) x v)
      (mfderiv (𝓡 3) (𝓡 3) (pre hT t htW htS) x w) =
        ((F.event T hT).gJI.metric t.val).inner x v w := by
  have hderiv (z : Qc (𝓡 3) x) :
      mfderiv (𝓡 3) (𝓡 3) (forward W t.val) (pre hT t htW htS x)
        (mfderiv (𝓡 3) (𝓡 3) (pre hT t htW htS) x z) =
      mfderiv (𝓡 3) (𝓡 3) ((F.event T hT).abr t) x.val
        (mfderiv (𝓡 3) (𝓡 3) Subtype.val x z) := by
    have h := (mfderiv_comp_apply x
      ((aa6 W t.val).mdifferentiable (by simp) _)
      ((pVz hT t htW htS).mdifferentiable (by simp) x) z).symm
    exact h.trans (mfderiv_comp_apply x
      (((F.event T hT).abr t).contMDiff.mdifferentiable (by simp) x.val)
      ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) x) z)
  rw [← amg W t.val, hderiv v, hderiv w]
  exact (F.event T hT).bhk t x.val _ _
def post {b : ℝ} (A : az4 F.slice F.metric T b)
    (t : Icc T b) (htW : t.val ∈ W.interval)
    (htS : t.val ∈ F.lG → t.val = T) :
    (carrier hT).carrier → (slice W t.val).carrier :=
  fun x => ⟨A.identify t ((F.event T hT).abT.map x.val), htW, by
    by_cases hs : t.val ∈ F.lG
    · have heq := htS hs
      rcases t with ⟨t, ht⟩
      dsimp only at heq
      subst t
      rw [gJH F T hT, A.bqI]
      exact (F.event T hT).abT.mapsTo_interior x.property
    · rw [eb9 F t.val hs]
      exact mem_univ _⟩
@[simp] theorem yaO {b : ℝ} (A : az4 F.slice F.metric T b)
    (t : Icc T b) (htW : t.val ∈ W.interval)
    (htS : t.val ∈ F.lG → t.val = T) (x : (carrier hT).carrier) :
    forward W t.val (post hT A t htW htS x) =
      A.identify t ((F.event T hT).abT.map x.val) := rfl
theorem pVA {b : ℝ} (A : az4 F.slice F.metric T b)
    (t : Icc T b) (htW : t.val ∈ W.interval)
    (htS : t.val ∈ F.lG → t.val = T) :
    Qo (𝓡 3) (𝓡 3) ∞ (post hT A t htW htS) :=
  (ContMDiff.subtypeVal_comp_iff (cTJ W t.val) _).mp
    ((A.identify t).contMDiff.comp
      (F.event T hT).abT.fov.contMDiff)
theorem yaI {b : ℝ} (A : az4 F.slice F.metric T b)
    (t : Icc T b) (htW : t.val ∈ W.interval)
    (htS : t.val ∈ F.lG → t.val = T) :
    Topology.IsOpenEmbedding (post hT A t htW htS) := by
  apply Topology.IsOpenEmbedding.of_comp _ (az5 W t.val)
  exact (A.identify t).toHomeomorph.isOpenEmbedding.comp
    (isOpen_interior.isOpenEmbedding_subtypeVal.comp
      (F.event T hT).abT.fZE.toHomeomorph.isOpenEmbedding)
theorem yaL {b : ℝ} (A : az4 F.slice F.metric T b)
    (t : Icc T b) (htW : t.val ∈ W.interval)
    (htS : t.val ∈ F.lG → t.val = T)
    (x : (carrier hT).carrier) (v w : Qc (𝓡 3) x) :
    (metric W t.val).inner (post hT A t htW htS x)
      (mfderiv (𝓡 3) (𝓡 3) (post hT A t htW htS) x v)
      (mfderiv (𝓡 3) (𝓡 3) (post hT A t htW htS) x w) =
        (((F.event T hT).iAi A.flow).metric t.val).inner x v w := by
  have hderiv (z : Qc (𝓡 3) x) :
      mfderiv (𝓡 3) (𝓡 3) (forward W t.val) (post hT A t htW htS x)
        (mfderiv (𝓡 3) (𝓡 3) (post hT A t htW htS) x z) =
      mfderiv (𝓡 3) (𝓡 3) (A.identify t) ((F.event T hT).abT.map x.val)
        (mfderiv (𝓡 3) (𝓡 3) (F.event T hT).abT.dd2 x z) := by
    have h := (mfderiv_comp_apply x
      ((aa6 W t.val).mdifferentiable (by simp) _)
      ((pVA hT A t htW htS).mdifferentiable (by simp) x) z).symm
    exact h.trans (mfderiv_comp_apply x
      ((A.identify t).contMDiff.mdifferentiable (by simp) _)
      ((F.event T hT).abT.fov.contMDiff.mdifferentiable
        (by simp) x) z)
  rw [← amg W t.val, hderiv v, hderiv w]
  exact A.amg t ((F.event T hT).abT.map x.val) _ _
theorem yaP {b : ℝ} (A : az4 F.slice F.metric T b)
    (hTW : T ∈ W.interval) :
    range (forward W T ∘
      post hT A ⟨T, le_rfl, A.ordered.le⟩ hTW (fun _ => rfl)) =
        interior (F.event T hT).at5 := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    change A.identify ⟨T, le_rfl, A.ordered.le⟩
      ((F.event T hT).abT.map x.val) ∈ _
    rw [A.bqI]
    exact (F.event T hT).abT.mapsTo_interior x.property
  · intro hy
    obtain ⟨x, hx, hxy⟩ := (F.event T hT).abT.image_interior.symm ▸ hy
    refine ⟨⟨x, hx⟩, ?_⟩
    exact (A.bqI ((F.event T hT).abT.map x)).trans hxy
theorem yaK {b : ℝ} (A : az4 F.slice F.metric T b)
    (hTW : T ∈ W.interval) :
    Function.Surjective (post hT A ⟨T, le_rfl, A.ordered.le⟩ hTW (fun _ => rfl)) := by
  intro y
  have hy : y.val ∈ interior (F.event T hT).at5 := by
    simpa only [gJH F T hT] using y.property.2
  obtain ⟨x, hx⟩ := (yaP hT A hTW).symm ▸ hy
  exact ⟨x, Subtype.ext hx⟩
theorem yaM (a b : ℝ) (hab : a < b)
    (hJ : Icc a b ⊆ F.vO) (hfree : Disjoint F.lG (Ioc a b))
    (s t : Ico (F.event T hT).kQ T) (hs : s.val ∈ Icc a b) (ht : t.val ∈ Icc a b)
    (hsW : s.val ∈ W.interval) (htW : t.val ∈ W.interval)
    (hsS : s.val ∉ F.lG) (htS : t.val ∉ F.lG)
    (x : (carrier hT).carrier) :
    (F.am3 a b hab hJ hfree).transport ⟨s.val, hs⟩ ⟨t.val, ht⟩
      (forward W s.val (pre hT s hsW hsS x)) =
        forward W t.val (pre hT t htW htS x) :=
  F.cH5 T hT a b hab hJ hfree
    s.val t.val hs ht s.property t.property x.val
theorem yaQ {b : ℝ} (A : az4 F.slice F.metric T b)
    (s t : Icc T b) (hsW : s.val ∈ W.interval) (htW : t.val ∈ W.interval)
    (hsS : s.val ∈ F.lG → s.val = T)
    (htS : t.val ∈ F.lG → t.val = T) (x : (carrier hT).carrier) :
    A.transport s t (forward W s.val (post hT A s hsW hsS x)) =
      forward W t.val (post hT A t htW htS x) := by
  simp only [yaO, az4.transport, Diffeomorph.symm_apply_apply]
theorem yaN {b : ℝ} (hTb : T < b)
    (bX0 : Icc T b ⊆ F.vO) (l7e : Disjoint F.lG (Ioc T b))
    (a c : ℝ) (hac : a < c) (hJ : Icc a c ⊆ F.vO)
    (hfree : Disjoint F.lG (Ioc a c))
    (s t : Icc T b) (hs : s.val ∈ Icc a c) (ht : t.val ∈ Icc a c)
    (hsW : s.val ∈ W.interval) (htW : t.val ∈ W.interval)
    (hsS : s.val ∈ F.lG → s.val = T)
    (htS : t.val ∈ F.lG → t.val = T) (x : (carrier hT).carrier) :
    (F.am3 a c hac hJ hfree).transport ⟨s.val, hs⟩ ⟨t.val, ht⟩
      (forward W s.val
        (post hT (F.am3 T b hTb bX0 l7e) s hsW hsS x)) =
      forward W t.val
        (post hT (F.am3 T b hTb bX0 l7e) t htW htS x) := by
  rw [F.clT a c T b hac hJ hfree hTb bX0 l7e
    s.val t.val hs ht s.property t.property]
  exact yaQ hT _ s t hsW htW hsS htS x
end PoincareMT.alE.bnc.brq
end
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
theorem a6T.yaR
    {A B : l5.{u}}
    {g : ℝ → RiemannianMetric 3 A.carrier} {gT : RiemannianMetric 3 B.carrier}
    {f : A.carrier → B.carrier} {U : Set A.carrier} {T : ℝ}
    (h : a6T A B g gT f U T)
    (hf : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f) :
    a6T A A g (gT.atF f hf) id U T := by
  intro q hq C hC hCt hCU k a b ε hε
  obtain ⟨d, hd, hbound⟩ := h q hq C hC hCt hCU k a b ε hε
  refine ⟨d, hd, ?_⟩
  intro t htd htT z hz
  have iJ :
      bd6 (gT.atF f hf)
          (fun w => id ((extChartAt (𝓡 3) q).symm w)) a b =ᶠ[𝓝 z]
        bd6 gT (fun w => f ((extChartAt (𝓡 3) q).symm w)) a b := by
    filter_upwards [(isOpen_extChartAt_target q).mem_nhds (hCt hz)] with w hw
    have hc := ((contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt
      ((isOpen_extChartAt_target q).mem_nhds hw)).mdifferentiableAt (by simp)
    have hfc := mfderiv_comp w
      ((hf.contMDiff _).mdifferentiableAt (by simp)) hc
    change gT.inner (f ((extChartAt (𝓡 3) q).symm w))
        (mfderiv (𝓡 3) (𝓡 3) f _
          (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) q).symm w _))
        (mfderiv (𝓡 3) (𝓡 3) f _
          (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) q).symm w _)) =
      gT.inner (f ((extChartAt (𝓡 3) q).symm w))
        (mfderiv (𝓡 3) (𝓡 3) (f ∘ (extChartAt (𝓡 3) q).symm) w _)
        (mfderiv (𝓡 3) (𝓡 3) (f ∘ (extChartAt (𝓡 3) q).symm) w _)
    rw [hfc]
    rfl
  rw [(iJ.iteratedFDeriv ℝ k).self_of_nhds]
  exact hbound t htd htT z hz
namespace amG
variable {g₀ : k5} {K : agd} {P : aEX}
  {S : ℝ → l5.{u}}
  {g : ∀ t, RiemannianMetric 3 (S t).carrier} {T : ℝ}
  (E : amG g₀ K P S g T)
theorem yaS {J : Set ℝ} (F : bY 3 (S T).carrier J)
    (hF : F.metric T = g T) :
    a6T
      ((S E.kQ).bUd (ak4.c3f (U := E.acu)))
      ((S E.kQ).bUd (ak4.c3f (U := E.acu)))
      E.gJI.metric ((E.iAi F).metric T) id univ T := by
  simp only [gJI, iAi,
    l5.fZF, ak4.fZG,
    bY.cAk, bY.caM, hF]
  let V := ak4.c3f (U := E.acu)
  let C := (S E.kQ).bUd V
  have h₀ : a6T C (S T)
      (fun t => (S E.kQ).cKh V (E.aiO.metric t))
      (g T) E.abT.dd2 univ T :=
    E.yaT.bUd V subset_rfl
  have h := a6T.yaR (A := C) (B := S T) h₀
    E.abT.fov
  exact h
end amG
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.alE.dd1
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g₀ : RiemannianMetric 3 M}
theorem yae {g h : RiemannianMetric 3 M}
    (D : aO g) (D' : aO h) (heq : g = h) (t : ℝ) :
    b4s D t ↔ b4s D' t := by
  subst h
  have hneg (x : M) : D.agn x = D'.agn x := by
    simp only [aO.agn, aO.a1j,
      D.bHY D']
  simp only [b4s, D.aMm D', hneg]
theorem x98
    (hunique : cIT 3 M) (A : Solution g₀) (a : ℝ) (ha : 0 ≤ a)
    (D₀ : aO g₀) (aLl : b4s D₀ a) :
    b4s (fZD hunique A a ha |>.connection a) a := by
  exact (yae _ D₀ (pVg hunique A a ha) a).mpr aLl
theorem yaf (a : ℝ) (ha : 0 ≤ a) {t : ℝ}
    (ht : a ≤ t ∧ ENNReal.ofReal t < ENNReal.ofReal a + lifetime g₀) :
    ∃ b : ℝ, t < b ∧
      Ico a b ⊆ {s : ℝ | a ≤ s ∧ ENNReal.ofReal s < ENNReal.ofReal a + lifetime g₀} := by
  obtain ⟨B, hB⟩ := l62 (sub_nonneg.mpr ht.1)
    ((iAf ha ht.1).mpr ht.2)
  refine ⟨a + B.time, by linarith, ?_⟩
  intro s hs
  exact ⟨hs.1, (iAf ha hs.1).mp (iAg B (by linarith [hs.2]))⟩
theorem x97
    (hunique : cIT 3 M) (A : Solution g₀) (a : ℝ) (ha : 0 ≤ a)
    (gIE : ∀ b : ℝ, a < b → ∀ F : bY 3 M (Ico a b),
      b4s (F.connection a) a → ibh a b F)
    (z5 : b4s (fZD hunique A a ha |>.connection a) a) :
    ∀ t ∈ {s : ℝ | a ≤ s ∧ ENNReal.ofReal s < ENNReal.ofReal a + lifetime g₀},
      b4s (fZD hunique A a ha |>.connection t) t := by
  intro t ht
  obtain ⟨b, htb, hsub⟩ := yaf a ha ht
  have hab : a < b := ht.1.trans_lt htb
  let F := Poincare.Geometry.bY.ad8.asr
    (fZD hunique A a ha) hsub ordConnected_Ico
    ⟨a, ⟨le_rfl, hab⟩, (a + b) / 2, ⟨by linarith, by linarith⟩, by linarith⟩
  exact (gIE b hab F z5).daK t ⟨ht.1, htb⟩
end PoincareMT.alE.dd1
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
namespace b1A
theorem lFj {epsilon : ℝ} {J : Set ℝ}
    (B : ℝ → abl)
    (hB : ∀ s ∈ J, ∀ (z : e8) (a b : ℝ) (v w : aiK z),
      B s z (a • v) (b • w) = a * b * B s z v w)
    (h : aiP epsilon J B) :
    aiP epsilon J (fun s => pullback (B s)) := by
  obtain ⟨hsmooth, bound, hbound, nQ⟩ := h
  refine ⟨fun s hs => fTb (B s) (hB s hs) (hsmooth s hs), bound, hbound, ?_⟩
  intro s hs z hz
  rw [in7 (B s) (hB s hs)]
  exact nQ s hs (space z) (et5 hz)
end b1A
namespace zS
open b1A
variable {F : uO.{u}} {t epsilon : ℝ}
  (N : zS F t epsilon)
theorem l7k :
    aiP epsilon (Ioc (-1 : ℝ) 0)
      (avJ N.alC (N.cO ∘ space)) := by
  let B := avJ N.alC N.cO
  have hB : ∀ s ∈ Ioc (-1 : ℝ) 0,
      ∀ (z : e8) (a b : ℝ) (v w : aiK z),
        B s z (a • v) (b • w) = a * b * B s z v w := by
    intro s hs z a b v w
    simp only [B, avJ, dif_pos hs,
      abI.abL, map_smul, smul_apply, smul_eq_mul]
    ring
  apply aiP.congr
    (B' := fun s => pullback (B s)) ?_ (lFj B hB N.aj0)
  intro s hs z hz v w
  have jU : Qu ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
      N.cO (space z) :=
    (N.acz.contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
      ⟨mem_univ _, et5 hz⟩)).mdifferentiableAt (by simp)
  have bmt := bT9.mdifferentiable (by simp) z
  simp only [B, avJ, dif_pos hs, pullback, Function.comp_apply,
    mfderiv_comp z jU bmt, ContinuousLinearMap.comp_apply, pV0]
def reversed : zS F t epsilon :=
  { N with
    coordinate := (domain epsilon).trans N.coordinate
    cO := N.cO ∘ space
    cO_eq := fun z => N.cO_eq (domain epsilon z)
    acz := by
      apply N.acz.comp bT9.contMDiffOn
      intro z hz
      exact ⟨mem_univ _, et5 hz.2⟩
    dD := space ∘ N.dD
    aa3 := fun x hx => et5 (N.aa3 x hx)
    dD_left := by
      intro z
      change space (N.dD (N.coordinate (domain epsilon z))) = _
      rw [N.dD_left]
      simp [space, domain]
    dD_right := by
      intro x hx
      change N.cO (space (space (N.dD x))) = x
      rw [ihO]
      exact N.dD_right x hx
    afX := bT9.comp_contMDiffOn N.afX
    amF := by
      apply N.amF.trans
      apply image_congr
      rintro ⟨q, z⟩ ⟨_, hz⟩
      have hz' : z = 0 := hz
      subst z
      simp [space]
    aj0 := N.l7k }
@[simp] theorem gyD : N.reversed.center = N.center := rfl
@[simp] theorem jDL : N.reversed.scale = N.scale := rfl
@[simp] theorem bkQ : N.reversed.carrier = N.carrier := rfl
@[simp] theorem oVc : N.reversed.lK = N.lK := rfl
@[simp] theorem aflm : N.reversed.alC = N.alC := rfl
@[simp] theorem eQj (z : e8) :
    N.reversed.cO z = N.cO (z.1, -z.2) := rfl
@[simp] theorem bL8 (x : (F.slice t).carrier) :
    N.reversed.dD x = ((N.dD x).1, -(N.dD x).2) := rfl
@[simp] theorem pV4 (hepsilon : epsilon < 1 / 2) :
    N.reversed.atU hepsilon = (N.atU hepsilon).reversed := rfl
@[simp] theorem afln (hepsilon : epsilon < 1 / 2) (a b : ℝ) :
    (N.reversed.atU hepsilon).region a b = (N.atU hepsilon).region (-b) (-a) := by
  rw [N.pV4, d9.b1u]
end zS
namespace bcK
variable {F : uO.{u}} {T epsilon delta rho : ℝ}
  {E : awo F T} {H : apt E epsilon}
  {N : aIR E delta} (C : bcK H N rho)
def reversed : bcK H N.reversed rho where
  point := C.point
  bTh := C.bTh
  carrier := C.carrier
  arX := C.arX
  cTz := C.cTz
  ecR := C.ecR
  dU3 := C.dU3
  dU4 := C.dU4
  chb := C.chb
  ddK := C.ddK
@[simp] theorem aflo : C.reversed.point = C.point := rfl
@[simp] theorem bkQ : C.reversed.carrier = C.carrier := rfl
@[simp] theorem aflp : C.reversed.cTz = C.cTz := rfl
end bcK
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.av6
variable {G : uO.{u}} {T : ℝ}
  {E : awo G T} {K : aRs E} (e : av6 K)
theorem bJe (n : ℕ) : IsConnected (e.tail n) := by
  obtain ⟨x, hx, heq⟩ := e.gIO n
  rw [heq]
  exact isConnected_connectedComponentIn_iff.mpr hx
include e in
theorem l7l : ¬ Qi K.component := by
  intro hK
  let : CompactSpace K.component := isCompact_iff_compactSpace.mp hK
  exact e.chb 0 univ isCompact_univ (subset_univ _)
end PoincareMT.av6
namespace PoincareMT.arM
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qk M] [Qq M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {G : uO.{u}} {T : ℝ}
  {H : zX G T M}
theorem ybJ (Q : arM H)
    (K : aRs Q.extension) (e : av6 K) (q : ℝ) :
    ∃ n, ∀ x ∈ e.tail n, q < Q.arD x.val := by
  have hK : IsClosed K.component := K.arX ▸ isClosed_connectedComponent
  have hcompact : Qi {x : K.component | Q.arD x.val ≤ q} := by
    change IsCompact (Subtype.val ⁻¹' {x | Q.arD x ≤ q})
    apply hK.isClosedEmbedding_subtypeVal.isCompact_preimage
    simpa only [Q.bcI] using Q.gIT q
  obtain ⟨n, hn⟩ := e.exhaustion.exists_superset_of_isCompact hcompact
  obtain ⟨z, hz, htail⟩ := e.gIO n
  refine ⟨n, fun x hx => lt_of_not_ge fun hle => ?_⟩
  have hout : x ∈ (e.exhaustion n)ᶜ := by
    rw [htail] at hx
    exact connectedComponentIn_subset _ _ hx
  exact hout (hn hle)
end PoincareMT.arM
end
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.aGO
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qk M] [Qq M] [T2Space M] [T3Space M] [SecondCountableTopology M]
  {G : uO.{u}} {T : ℝ} {H : zX G T M}
  {L : bjx H} {N : btY H}
  {F : kW.{u}} {I : aGo F T}
  (B : aGO H L N I)
def brs (σ : Ico H.reference.kQ T) : Ico I.akS.start T :=
  ⟨σ.1, B.cvk.le.trans σ.2.1, σ.2.2⟩
def edo (Q : arM H)
    [Nonempty (Q.extension.extended.slice T).carrier] (σ : Ico H.reference.kQ T) :
    ak4 (F.slice σ.1) (Q.extension.extended.slice T)
      (B.aL3 σ ⁻¹' H.reference.anV) univ where
  map := Q.dFH ∘ B.aL3 σ
  inverse := (B.aL3 σ).symm ∘ Q.bek
  aoi := by
    apply eq_univ_of_forall
    intro z
    refine ⟨(B.aL3 σ).symm (Q.bek z), ?_, ?_⟩
    · simpa only [mem_preimage, Diffeomorph.apply_symm_apply] using Q.pX9 z
    · simp only [Function.comp_apply, Diffeomorph.apply_symm_apply, Q.jYi]
  axZ := by
    ext x
    constructor
    · rintro ⟨z, _, rfl⟩
      simpa only [mem_preimage, Function.comp_apply, Diffeomorph.apply_symm_apply] using
        Q.pX9 z
    · intro hx
      refine ⟨Q.dFH (B.aL3 σ x), mem_univ _, ?_⟩
      simp only [Function.comp_apply, Q.l8Q hx, Diffeomorph.symm_apply_apply]
  tA := by
    intro x hx
    simp only [Function.comp_apply, Q.l8Q hx, Diffeomorph.symm_apply_apply]
  z7 := by
    intro z _
    simp only [Function.comp_apply, Diffeomorph.apply_symm_apply, Q.jYi]
  agA := Q.l8P.comp
    (B.aL3 σ).contMDiff.contMDiffOn (fun _ hx => hx)
  yF := ((B.aL3 σ).symm.contMDiff.comp
    Q.iyp).contMDiffOn
theorem pYb (Q : arM H)
    (σ : Ico H.reference.kQ T) :
    IsOpen (B.aL3 σ ⁻¹' H.reference.anV) :=
  Q.jVA.preimage (B.aL3 σ).continuous
theorem pYc (σ : Ico H.reference.kQ T)
    (t : ℝ) (ht : t ∈ Ico H.reference.kQ T) (x : (F.slice σ.1).carrier) :
    H.reference.scalar t (B.aL3 σ x) =
      ((I.akS.brr (B.brs σ)).connection t).aF x := by
  rw [I.akS.jXY]
  have hc := B.jXt t ht
    ((I.akS.identify (B.brs σ)).symm x)
  rw [B.edl σ] at hc
  simpa only [brs, Diffeomorph.apply_symm_apply] using hc
theorem yg2 (t : Ico H.reference.kQ T)
    (x : (F.slice I.akS.start).carrier) (v w : Qc (𝓡 3) x) :
    (H.reference.flow.metric t.1).inner (B.bhE x)
      (mfderiv (𝓡 3) (𝓡 3) B.bhE x v)
      (mfderiv (𝓡 3) (𝓡 3) B.bhE x w) =
        (I.akS.flow.metric t.1).inner x v w := by
  have heq : B.bhE = B.aL3 t ∘
      I.akS.identify (B.brs t) :=
    funext (B.edl t)
  rw [heq, mfderiv_comp x
    ((B.aL3 t).contMDiff.mdifferentiable (by simp) _)
    ((I.akS.identify (B.brs t)).contMDiff.mdifferentiable (by simp) _)]
  exact B.pU5 t x v w
theorem ygY (σ : Ico H.reference.kQ T)
    (t : Ico H.reference.kQ T) (x : (F.slice σ.1).carrier)
    (v w : Qc (𝓡 3) x) :
    (H.reference.flow.metric t.1).inner (B.aL3 σ x)
      (mfderiv (𝓡 3) (𝓡 3) (B.aL3 σ) x v)
      (mfderiv (𝓡 3) (𝓡 3) (B.aL3 σ) x w) =
        ((I.akS.brr (B.brs σ)).metric t.1).inner x v w := by
  let e := I.akS.identify (B.brs σ)
  have heq : B.bhE = B.aL3 σ ∘ e :=
    funext (B.edl σ)
  have lP : Qo (𝓡 3) (𝓡 3) ∞ B.bhE := by
    rw [heq]
    exact (B.aL3 σ).contMDiff.comp e.contMDiff
  have heq' : B.bhE ∘ e.symm = B.aL3 σ := by
    funext y
    simp only [heq, Function.comp_apply, Diffeomorph.apply_symm_apply]
  have hd := mfderiv_comp x (lP.mdifferentiable (by simp) _)
    (e.symm.contMDiff.mdifferentiable (by simp) _)
  rw [heq'] at hd
  have hpoint : B.bhE (e.symm x) = B.aL3 σ x :=
    congrFun heq' x
  rw [hd, I.akS.l8t]
  change (H.reference.flow.metric t.1).inner (B.aL3 σ x)
    (mfderiv (𝓡 3) (𝓡 3) B.bhE (e.symm x) (mfderiv (𝓡 3) (𝓡 3) e.symm x v))
    (mfderiv (𝓡 3) (𝓡 3) B.bhE (e.symm x) (mfderiv (𝓡 3) (𝓡 3) e.symm x w)) = _
  rw [← hpoint]
  exact B.yg2 t (e.symm x) _ _
theorem ygS (σ : Ico H.reference.kQ T) :
    B.aL3 σ ⁻¹' H.reference.anV =
      {x | ∃ C : ℝ, ∀ t₀ : ℝ, t₀ < T → ∃ t ∈ Ico σ.1 T, t₀ < t ∧
        ((I.akS.brr (B.brs σ)).connection t).aF x ≤ C} := by
  ext x
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C, fun t₀ ht₀ => ?_⟩
    obtain ⟨t, ht, htr, hbound⟩ := hC (max t₀ σ.1) (max_lt ht₀ σ.2.2)
    refine ⟨t, ⟨((le_max_right _ _).trans_lt ht).le, htr.2⟩,
      (le_max_left _ _).trans_lt ht, ?_⟩
    rwa [← B.pYc σ t htr]
  · rintro ⟨C, hC⟩
    refine ⟨C, fun t₀ ht₀ => ?_⟩
    obtain ⟨t, ht, hlt, hbound⟩ := hC t₀ ht₀
    have htr : t ∈ Ico H.reference.kQ T := ⟨σ.2.1.trans ht.1, ht.2⟩
    refine ⟨t, hlt, htr, ?_⟩
    rwa [B.pYc σ t htr]
end PoincareMT.aGO
end
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.alE.cKj
variable {F : kW.{u}} {T : ℝ} (I : aGo F T)
def connection (t : ℝ) : aO (metric F T t) :=
  ajG.connection F T (ba5 (F.slice 0)) (bcB (F.metric 0) T) t
include I
theorem aLV (t : ℝ) (ht : 0 ≤ t) : Qi (univ : Set (slice F T t).carrier) := by
  by_cases h : t < T
  · have htF : t ∈ F.vO := I.azJ ▸ (show t ∈ Ico 0 T from ⟨ht, h⟩)
    exact a11.relabel
      (C := fun p => Qi (univ : Set p.1.carrier))
      (ajG.bA9 F T (ba5 (F.slice 0)) (bcB (F.metric 0) T) h).symm
      (F.aLV t htF)
  · let := fZ0 F T (le_of_not_gt h)
    exact isCompact_univ
theorem cJs (t : ℝ) (ht : 0 ≤ t) :
    chd (slice F T t) := by
  by_cases h : t < T
  · have htF : t ∈ F.vO := I.azJ ▸ (show t ∈ Ico 0 T from ⟨ht, h⟩)
    simpa only [slice, ajG.slice, ajG.family, if_pos h] using
      F.cJs t htF
  · let := fZ0 F T (le_of_not_gt h)
    rintro ⟨f, _⟩
    exact isEmptyElim (f (Classical.arbitrary aSh, ⟨0, by norm_num⟩))
theorem daV : Nonempty (slice F T 0).carrier := by
  obtain ⟨x⟩ := F.daV
  exact ⟨ajG.bel F T (ba5 (F.slice 0))
    (bcB (F.metric 0) T) 0 I.a6V x⟩
theorem cJt : ∀ x : (slice F T 0).carrier,
    (connection (F := F) (T := T) 0).iQ x ≤ 1 ∧
      ∀ r : ℝ, 0 < r → r ≤ 1 →
        ENNReal.ofReal (a3R.toReal * r ^ 3 / 2) ≤
          m7 (metric F T 0) ((metric F T 0).ball x r) := by
  have hcopy (p q : a11.bln.{u}) (h : p = q)
      (D : aO p.2)
      (hD : ∀ x : p.1.carrier, D.iQ x ≤ 1 ∧
        ∀ r : ℝ, 0 < r → r ≤ 1 →
          ENNReal.ofReal (a3R.toReal * r ^ 3 / 2) ≤
            m7 p.2 (p.2.ball x r)) :
      ∀ x : q.1.carrier,
        (a11.relabel (C := fun z => aO z.2) h D).iQ x ≤ 1 ∧
          ∀ r : ℝ, 0 < r → r ≤ 1 →
            ENNReal.ofReal (a3R.toReal * r ^ 3 / 2) ≤
              m7 q.2 (q.2.ball x r) := by
    subst q
    exact hD
  unfold connection ajG.connection
  rw [dif_pos I.a6V]
  exact hcopy ⟨F.slice 0, F.metric 0⟩ _
    (ajG.bA9 F T (ba5 (F.slice 0))
      (bcB (F.metric 0) T) I.a6V).symm (F.connection 0) F.cJt
theorem pXl : F.lG.Finite := by
  apply I.akS.l66.subset
  intro t ht
  exact ⟨ht, I.azJ ▸ F.aiI ht⟩
omit I in
theorem jXR (U : ℝ) (hU : U ∈ ajG.bUf F T)
    [Nonempty (slice F T U).carrier] : U ∈ F.lG := by
  rcases mem_insert_iff.mp hU with hEq | hold
  · subst U
    let := fZ0 F T le_rfl
    obtain ⟨x⟩ := (inferInstance : Nonempty (slice F T T).carrier)
    exact isEmptyElim x
  · exact hold
theorem l8k (U : ℝ) (hU : U ∈ ajG.bUf F T)
    [IsEmpty (slice F T U).carrier] : U = T := by
  rcases mem_insert_iff.mp hU with hEq | hold
  · exact hEq
  · have hUF := F.aiI hold
    have hUT : U < T := (I.azJ ▸ hUF).2
    obtain ⟨x⟩ := I.b2v U hUF
    have y : (slice F T U).carrier := ajG.bel F T (ba5 (F.slice 0))
      (bcB (F.metric 0) T) U hUT x
    exact isEmptyElim y
end PoincareMT.alE.cKj
end
end
section
noncomputable section
open Set TopologicalSpace
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aCQ
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qk M] [Qq M] [T2Space M] [T3Space M] [SecondCountableTopology M]
  {g : RiemannianMetric 3 M} {K : agd}
  {g₀ : k5} {I : aPV K g}
  (R : aCQ g₀ I)
omit [Qk M] [Qq M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] in
theorem l8z :
    closure (R.collapse '' (I.aAn : Set M)) ⊆
      R.collapse '' ((I.aAn : Set M) ∪ I.b9.lK) := by
  change closure (R.collapse '' I.b9.region (-I.b9.epsilon⁻¹) 0) ⊆ _
  rw [← R.dqp, closure_eq_self_union_frontier, frontier_compl]
  intro y hy
  rcases hy with hy | hy
  · rw [R.dqp] at hy
    exact image_mono subset_union_left hy
  · have hb := frontier_closure_subset hy
    rw [← R.bTK] at hb
    exact image_mono subset_union_right hb
theorem l8A {y : R.output.carrier}
    (hy : y ∈ closure (R.collapse '' (I.aAn : Set M))) :
    ContinuousAt R.bm5 y := by
  obtain ⟨x, hx, rfl⟩ := R.l8z hy
  have hxc : x ∈ I.bMM := hx.elim
    (fun h => I.cvn h)
    (fun h => I.dFG h)
  exact ((R.eb3 _ (mem_image_of_mem _ hxc)).contMDiffAt
    ((R.jX3 I.bMM subset_rfl).mem_nhds
      (mem_image_of_mem _ hxc))).continuousAt
theorem yfk (U : Opens M)
    (hU : Disjoint (U : Set M) I.b9.lK) :
    IsClosed {p : U × R.output.carrier |
      p.1.val ∈ I.aAn ∧ R.collapse p.1.val = p.2} := by
  let S : Set (U × R.output.carrier) :=
    {p | p.1.val ∈ I.aAn ∧ R.collapse p.1.val = p.2}
  have hy : ∀ p ∈ closure S,
      p.2 ∈ closure (R.collapse '' (I.aAn : Set M)) := by
    apply closure_minimal
    · intro p hp
      exact subset_closure ⟨p.1.val, hp.1, hp.2⟩
    · exact isClosed_closure.preimage continuous_snd
  have heq : EqOn (fun p : U × R.output.carrier => R.bm5 p.2)
      (fun p => p.1.val) S := by
    intro p hp
    change R.bm5 p.2 = p.1.val
    rw [← hp.2]
    exact R.b6U (I.cvn hp.1)
  have heqc : EqOn (fun p : U × R.output.carrier => R.bm5 p.2)
      (fun p => p.1.val) (closure S) := heq.of_subset_closure
    (fun p hp => ((R.l8A (hy p hp)).comp
      continuous_snd.continuousAt).continuousWithinAt)
    (continuous_subtype_val.comp continuous_fst).continuousOn subset_closure subset_rfl
  apply isClosed_of_closure_subset
  intro p hp
  obtain ⟨x, hx, hxy⟩ := R.l8z (hy p hp)
  have hxc : x ∈ I.bMM := hx.elim
    (fun h => I.cvn h)
    (fun h => I.dFG h)
  have hxp : x = p.1.val := by
    rw [← R.b6U hxc, hxy]
    exact heqc hp
  have hneg : x ∈ I.aAn := hx.resolve_right (fun hxS =>
    Set.disjoint_left.mp hU (hxp ▸ p.1.property) hxS)
  exact ⟨hxp ▸ hneg, hxp ▸ hxy⟩
end PoincareMT.aCQ
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
namespace apc
variable {F : kW.{u}} {W : al9 F}
  (H : apc W) (t : ℝ) (ht : t ∈ H.generalized.interval)
  (l7 : t ∉ F.lG)
include l7 in
theorem maR : range (H.history.forward t ht) = univ :=
  (H.b2n t ht).trans (eb9 F t l7)
def jY6 : Diffeomorph (𝓡 3) (𝓡 3)
    (H.generalized.slice t).carrier (F.slice t).carrier ∞ where
  toFun := H.history.forward t ht
  invFun := H.history.inverse t ht
  left_inv := H.history.tA t ht
  right_inv x := H.history.z7 t ht (by
    rw [H.maR t ht l7]
    exact mem_univ x)
  contMDiff_toFun := H.history.aa6 t ht
  contMDiff_invFun := by
    change ContMDiff (𝓡 3) (𝓡 3) ∞ (H.history.inverse t ht)
    apply contMDiffOn_univ.mp
    simpa only [H.maR t ht l7] using H.history.yF t ht
include ht l7 in
theorem ysh :
    Qi (univ : Set (H.generalized.slice t).carrier) := by
  apply (H.history.az5 t ht).isEmbedding.isCompact_iff.mpr
  rw [image_univ, H.maR t ht l7]
  exact F.aLV t (H.history.afN ht)
end apc
namespace aRq
variable {F : kW.{u}} {T : ℝ} (L : aRq F T)
def dFP (_L : aRq F T) : Set ℝ :=
  insert T (F.lG ∩ Ico 0 T)
theorem ysi : L.dFP.Finite :=
  L.l66.insert T
theorem ysj : T ∈ L.dFP := mem_insert _ _
theorem p1o {t : ℝ} (ht : t ∈ Ico 0 T) :
    t ∈ L.dFP ↔ t ∈ F.lG := by
  simp only [dFP, mem_insert_iff, mem_inter_iff]
  constructor
  · rintro (h | h)
    · exact (ht.2.ne h).elim
    · exact h.1
  · exact fun h => Or.inr ⟨h, ht⟩
theorem ysk (s : ℝ) (_hs : s ∈ L.dFP) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ L.dFP, t ≠ s → δ ≤ |t - s| := by
  have hopen := (L.ysi.sdiff (t := {s})).isClosed.isOpen_compl
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen s (by simp)
  refine ⟨δ, hδ, ?_⟩
  intro t ht hne
  by_contra h
  have hmem : t ∈ Metric.ball s δ := by
    simpa only [Metric.mem_ball, Real.dist_eq] using lt_of_not_ge h
  exact hball hmem ⟨ht, by simpa using hne⟩
end aRq
theorem dFO.jVx
    {F : kW.{u}} {T : ℝ} {L : aRq F T}
    (R : dFO L) (t : ℝ)
    (ht : t ∈ R.history.generalized.interval) (l7 : t ∉ L.dFP) :
    Qi (univ : Set (R.history.generalized.slice t).carrier) := by
  apply R.history.ysh t ht
  have ht' : t ∈ L.cvl.interval := R.history.aPg ▸ ht
  exact fun ae3 => l7 ((L.p1o
    (show t ∈ Ico 0 T from ht')).mpr ae3)
theorem apF.l2B
    {S : afB.{u}} {p : afC S.constants}
    {F : kW.{u}} {O : adG F}
    (old : apF p F O) (hp : S.avL p) :
    anJ * F.parameters.epsilon ≤ 1 / 200 := by
  rw [old.aaX, hp.ayk]
  have kF : S.setup.epsilon ≤ S.aiz.dVe := by
    linarith [S.aiz.jXc, S.setup.epsilon_pos]
  exact (mul_le_mul_of_nonneg_left kF cf6.le).trans
    (S.aiz.l6H.trans
      S.aiz.cKf.b2j)
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
universe u
namespace PoincareMT
variable (P : btn.{u}) {F : kW.{u}} {T : ℝ}
  {L : aRq F T} (R : dFO L)
include P
theorem btn.ysl (t : ℝ) (ht : t ∈ R.history.generalized.interval)
    (x : (R.history.generalized.slice t).carrier) :
    afA R.geometry.wC (⟨t, x⟩ : R.history.generalized.point) =
      (F.connection t).aF (R.history.history.forward t ht x) :=
  (aDq.aXs.dFd R.geometry P.m13 t x).trans
    (R.history.aBH t ht x).symm
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Function Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aDq.l9
open Poincare.l9.Realization
variable {F : uO.{u}}
  (R : bDt (bT8 F))
  {C : l5.{u}} {a q : ℝ} {J : mO}
  {U : TopologicalSpace.Opens C.carrier}
  (e : abI F C a q J.domain U)
  (hI : (ap5 a q e.iO J).domain ⊆ F.interval)
include hI
theorem l9R :
    Qo (gI 3) (gI 3) ∞ (ato R e) := by
  intro p
  obtain ⟨D⟩ := iA3 R e hI p
  let pL : (R.oZ.interval D.interval).Point × U :=
    (⟨p.1.val, D.aCc⟩, p.2)
  have hlocal : Qp (gI 3) (gI 3) ∞
      (fun z : (R.oZ.interval D.interval).Point × U =>
        ato R e
          (aGP (R.oZ.interval D.interval)
            (R.oZ.interval (ap5 a q e.iO J)) D.subset z.1,
            z.2)) pL := by
    have ht := R.oZ.aBh D.interval (bdP F D.box) D.b0J
    have hprod := ((ht pL.1).comp pL contMDiffAt_fst).prodMk
      (D.wA_smooth.comp pL contMDiffAt_snd)
    exact ((iBR F R D.box _).comp pL hprod).congr_of_eventuallyEq D.eWg
  exact ytF R _ D.interval D.subset
    D.bi9 pL (ato R e) hlocal
theorem ytG
    (p : (R.oZ.interval (ap5 a q e.iO J)).Point × U) :
    Injective (mfderiv (gI 3) (gI 3) (ato R e) p) := by
  obtain ⟨D⟩ := iA3 R e hI p
  let pL : (R.oZ.interval D.interval).Point × U :=
    (⟨p.1.val, D.aCc⟩, p.2)
  let j := aGP (R.oZ.interval D.interval)
    (R.oZ.interval (ap5 a q e.iO J)) D.subset
  let k := aGP (R.oZ.interval D.interval)
    (R.oZ.interval (bdP F D.box)) D.b0J
  have hj := (R.oZ.aBh D.interval _ D.subset pL.1).mdifferentiableAt
    (by simp)
  have hk := (R.oZ.aBh D.interval _ D.b0J pL.1).mdifferentiableAt
    (by simp)
  have ma9 : Surjective (mfderiv (gI 3) (gI 3)
      (Prod.map j (id : U → U)) pL) := by
    rw [mfderiv_prodMap hj mdifferentiableAt_id, mfderiv_id]
    have hlocal := R.foR _ D.interval D.subset D.bi9 pL.1
    exact Surjective.prodMap
      (hlocal.mfderivToContinuousLinearEquiv (by simp)).surjective (fun v => ⟨v, rfl⟩)
  have bB0 : Injective (mfderiv (gI 3) (gI 3)
      (Prod.map k D.wA) pL) := by
    rw [mfderiv_prodMap hk (D.wA_smooth.mdifferentiableAt (by simp))]
    exact Injective.prodMap
      (p1J R.oZ _ _ D.b0J pL.1)
      D.wA_injective
  have heq := D.eWg.mfderiv_eq (I := gI 3) (I' := gI 3)
  change mfderiv (gI 3) (gI 3)
      (ato R e ∘ Prod.map j id) pL =
    mfderiv (gI 3) (gI 3)
      (blp F R D.box ∘ Prod.map k D.wA) pL at heq
  have hlocal : Injective (mfderiv (gI 3) (gI 3)
      (ato R e ∘ Prod.map j id) pL) := by
    rw [heq]
    rw [mfderiv_comp pL ((iBR F R D.box _).mdifferentiableAt (by simp))
      (hk.prodMap (D.wA_smooth.mdifferentiableAt (by simp)))]
    exact (p1I F R D.box _).comp bB0
  rw [mfderiv_comp pL ((l9R R e hI _).mdifferentiableAt (by simp))
    (hj.prodMap mdifferentiableAt_id)] at hlocal
  have hc : Injective
    ((mfderiv (gI 3) (gI 3) (ato R e) p) ∘
      (mfderiv (gI 3) (gI 3) (Prod.map j id) pL)) := hlocal
  exact hc.of_comp_right ma9
noncomputable def clZ :
    auf R.e9
      (R.oZ.interval (ap5 a q e.iO J)) U where
  adn := hI
  tol9 := ato R e
  embedding := eVm R e
  asE := ecJ R e
  bAu := mbb R e
  bqJ := p1K R e
  smooth := l9R R e hI
  b09 := ytG R e hI
end PoincareMT.aDq.l9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter Function
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.Proofs.M12
end PoincareMT.Proofs.M12
open PoincareMT.aDq.l9
local notation "GeneralizedFlowCarrierConclusion" => PoincareMT.bDt
namespace PoincareMT.Proofs.wI
open PoincareMT.Proofs.M12
variable {F : uO.{u}}
  (R : GeneralizedFlowCarrierConclusion (bT8 F))
  {C : l5.{u}} {a q : ℝ} {J : mO}
  {U : TopologicalSpace.Opens C.carrier}
  (e : abI F C a q J.domain U)
private theorem yj1 (b : F.alS)
    {t t' : ℝ} (h : t = t') (ht : t ∈ (F.box b).interval)
    (ht' : t' ∈ (F.box b).interval) (y : (F.box b).carrier.carrier) :
    (⟨t, (F.box b).forward t ht y⟩ : F.point) =
      (⟨t', (F.box b).forward t' ht' y⟩ : F.point) := by
  subst t'
  rfl
theorem yj2
    (p : (R.oZ.interval (ap5 a q e.iO J)).Point × U)
    (D : pYT R e p) :
    ∃ psi : (F.box D.box).carrier.carrier → C.carrier,
      Qp (𝓡 3) (𝓡 3) ∞ psi (D.wA p.2) ∧
        (fun z => psi (D.wA z)) =ᶠ[𝓝 p.2] Subtype.val := by
  let s := bCH a q e.iO J p.1
  let T := a + s.val / q
  have hT : T = p.1.val := caW q e.iO a p.1.val
  have ht : T ∈ (F.box D.box).interval := hT.symm ▸ D.b0J D.aCc
  have nT : (fun z : U => ato R e (p.1, z)) =ᶠ[𝓝 p.2]
      (fun z => blp F R D.box
        (⟨p.1.val, D.b0J D.aCc⟩, D.wA z)) :=
    D.eWg.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt.tendsto
  have ag1 {z : U} (hz : ato R e (p.1, z) =
      blp F R D.box (⟨p.1.val, D.b0J D.aCc⟩, D.wA z)) :
      e.forward s.val s.property z.val = (F.box D.box).forward T ht (D.wA z) := by
    have agg := yj1 D.box hT ht
      (D.b0J D.aCc) (D.wA z)
    have hpoint := hz.trans agg.symm
    change (⟨T, e.forward s.val s.property z.val⟩ : F.point) =
      (⟨T, (F.box D.box).forward T ht (D.wA z)⟩ : F.point) at hpoint
    exact eq_of_heq (Sigma.mk.inj_iff.mp hpoint).2
  let psi : (F.box D.box).carrier.carrier → C.carrier :=
    e.inverse s.val s.property ∘ (F.box D.box).forward T ht
  have hbase := ag1 nT.eq_of_nhds
  have hinv : Qp (𝓡 3) (𝓡 3) ∞ (e.inverse s.val s.property)
      ((F.box D.box).forward T ht (D.wA p.2)) := by
    rw [← hbase]
    exact yjR e s p.2
  refine ⟨psi, hinv.comp _ ((F.box D.box).aa6 T ht _), ?_⟩
  filter_upwards [nT] with z hz
  change e.inverse s.val s.property ((F.box D.box).forward T ht (D.wA z)) = z.val
  rw [← ag1 hz]
  exact e.tA s.val s.property z.property
theorem yj3
    (hI : (ap5 a q e.iO J).domain ⊆ F.interval)
    (p : (R.oZ.interval (ap5 a q e.iO J)).Point × U) :
    ∃ phi : R.e9.Point → C.carrier,
      Qp (gI 3) (𝓡 3) ∞ phi (ato R e p) ∧
        (fun z => phi (ato R e z)) =ᶠ[𝓝 p] (fun z => z.2.val) := by
  obtain ⟨D⟩ := iA3 R e hI p
  let pL : (R.oZ.interval D.interval).Point × U :=
    (⟨p.1.val, D.aCc⟩, p.2)
  let pB : (R.oZ.interval (bdP F D.box)).Point ×
      (F.box D.box).carrier.carrier :=
    (⟨p.1.val, D.b0J D.aCc⟩, D.wA p.2)
  let inc := aGP (R.oZ.interval D.interval)
    (R.oZ.interval (ap5 a q e.iO J)) D.subset
  let pYU : (R.oZ.interval D.interval).Point × U →
      (R.oZ.interval (bdP F D.box)).Point ×
        (F.box D.box).carrier.carrier := fun z =>
    (aGP (R.oZ.interval D.interval)
      (R.oZ.interval (bdP F D.box)) D.b0J z.1, D.wA z.2)
  obtain ⟨cCH, h3E, pYV⟩ := yjO R D.box pB
  obtain ⟨psi, aad, yj4⟩ := yj2 R e p D
  have hpoint : ato R e p = blp F R D.box pB :=
    D.eWg.eq_of_nhds
  have yj5 : cCH (blp F R D.box pB) = D.wA p.2 :=
    pYV.eq_of_nhds
  have jw : Qp (gI 3) (𝓡 3) ∞ (psi ∘ cCH)
      (ato R e p) := by
    rw [hpoint]
    exact (yj5.symm ▸ aad).comp _ h3E
  have htime := R.oZ.aBh D.interval (bdP F D.box)
    D.b0J
  have hsnd : ContinuousAt
      (Prod.snd : (R.oZ.interval D.interval).Point × U → U) pL :=
    continuous_snd.continuousAt
  have az2 : ContinuousAt pYU pL :=
    (htime.continuous.continuousAt.comp continuous_fst.continuousAt).prodMk
      (D.wA_smooth.continuousAt.comp (x := pL) (f := Prod.snd) hsnd)
  have hlocal : (fun z => (psi ∘ cCH) (ato R e (Prod.map inc id z)))
      =ᶠ[𝓝 pL] (fun z => z.2.val) := by
    filter_upwards [D.eWg, az2.tendsto.eventually pYV,
      continuous_snd.continuousAt.tendsto.eventually yj4] with z hz hzb hzs
    change psi (cCH (ato R e (Prod.map inc id z))) = z.2.val
    change ato R e (Prod.map inc id z) =
      blp F R D.box (pYU z) at hz
    rw [hz, hzb]
    exact hzs
  have hinc : IsLocalDiffeomorph (𝓡∂ 1) (𝓡∂ 1) ∞ inc :=
    R.foR _ _ D.subset D.bi9
  have hmap : map (Prod.map inc (id : U → U)) (𝓝 pL) = 𝓝 p := by
    exact (hinc.isOpenMap.prodMap IsOpenMap.id).map_nhds_eq
      (hinc.contMDiff.continuous.prodMap continuous_id).continuousAt
  refine ⟨psi ∘ cCH, jw, ?_⟩
  rw [← hmap]
  exact hlocal
theorem yj6
    (hI : (ap5 a q e.iO J).domain ⊆ F.interval)
    {gamma : ℝ → R.e9.Point}
    {beta : ℝ → (R.oZ.interval
      (ap5 a q e.iO J)).Point × U}
    {B : Set ℝ} {r : ℝ} (hr : r ∈ B)
    (kN : ContMDiffWithinAt 𝓘(ℝ, ℝ) (gI 3) 1 gamma B r)
    (aam : ContinuousWithinAt beta B r)
    (heq : EqOn (ato R e ∘ beta) gamma B) :
    ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡 3) 1 (fun t => (beta t).2.val) B r := by
  obtain ⟨phi, jw, hleft⟩ := yj3 R e hI (beta r)
  have hpoint : ato R e (beta r) = gamma r := heq hr
  have hcomp : ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡 3) 1 (phi ∘ gamma) B r :=
    ((hpoint ▸ jw).of_le (by simp)).comp_contMDiffWithinAt r kN
  refine hcomp.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [aam.tendsto.eventually hleft, self_mem_nhdsWithin] with t ht hBt
    change (beta t).2.val = phi (gamma t)
    rw [← heq hBt]
    exact ht.symm
  · change (beta r).2.val = phi (gamma r)
    rw [← hpoint]
    exact hleft.eq_of_nhds.symm
theorem yjG
    (hI : (ap5 a q e.iO J).domain ⊆ F.interval)
    {gamma : ℝ → R.e9.Point} {B : Set ℝ} (hB : B.Nonempty)
    (kN : Qf 𝓘(ℝ, ℝ) (gI 3) 1 gamma B)
    (himage : MapsTo gamma B (range (ato R e))) :
    ∃ beta : ℝ → (R.oZ.interval
        (ap5 a q e.iO J)).Point × U,
      EqOn (ato R e ∘ beta) gamma B ∧ Qn beta B ∧
        Qf 𝓘(ℝ, ℝ) (𝓡 3) 1 (fun t => (beta t).2.val) B ∧
          ∀ t ∈ B, (beta t).1.val = R.e9.rW (gamma t) := by
  classical
  obtain ⟨r, hr⟩ := hB
  obtain ⟨p, hp⟩ := himage hr
  let : Nonempty ((R.oZ.interval
      (ap5 a q e.iO J)).Point × U) := ⟨p⟩
  let beta := Function.invFun (ato R e) ∘ gamma
  have heq : EqOn (ato R e ∘ beta) gamma B := by
    intro t ht
    exact Function.invFun_eq (himage ht)
  have hcomp : Qn (ato R e ∘ beta) B :=
    kN.continuousOn.congr (fun t ht => heq ht)
  have aam : Qn beta B :=
    (eVm R e).isInducing.continuousOn_iff.mpr hcomp
  refine ⟨beta, heq, aam, ?_, ?_⟩
  · intro t ht
    exact yj6 R e hI ht (kN t ht)
      (aam t ht) heq
  · intro t ht
    rw [← ecJ R e (beta t)]
    exact congrArg R.e9.rW (heq ht)
end PoincareMT.Proofs.wI
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Topology
universe u
local notation "M04.contMDiffOn_flow_curvatureDerivativeEnergy" => PoincareMT.aaH.contMDiffOn_flow_curvatureDerivativeEnergy
local notation "M04.contMDiff_tensorNorm_sq" => PoincareMT.aaH.contMDiff_tensorNorm_sq
local notation "M04.isSmoothCovariantTensor_riemannEvaluation" => PoincareMT.aaH.isSmoothCovariantTensor_riemannEvaluation
local notation "M04.laplacian_nonpos_of_isLocalMax" => PoincareMT.aaH.laplacian_nonpos_of_isLocalMax
namespace PoincareMT.M45
set_option maxHeartbeats 800000 in
theorem gxv
    {n : ℕ} {M : Type u} [Qb M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    [CompactSpace M] {T : ℝ} (hT : 0 < T)
    (F : bY n M (Icc 0 T))
    (oC : ∀ q : M, (F.connection 0).iQ q ≤ 1) :
    ∀ t ∈ Icc 0 (min T (1 / 16 : ℝ)), ∀ q : M,
      (F.connection t).iQ q ≤ 2 := by
  let N : M → ℝ → ℝ := fun q t => (F.connection t).iQ q
  let b : ℝ := min T (1 / 16)
  have hb : 0 ≤ b := le_min hT.le (by norm_num)
  have hsub : Icc 0 b ⊆ Icc 0 T := fun _ ht => ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
  have hbC : 16 * b ≤ 1 := by have := min_le_right T (1 / 16 : ℝ); dsimp [b]; linarith
  have hnonneg (q : M) (t : ℝ) : 0 ≤ N q t := Real.sqrt_nonneg _
  have hE : Qf (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => N p.2 p.1 ^ 2) (Icc 0 T ×ˢ univ) := by
    simpa only [N, aO.aXU] using
      M04.contMDiffOn_flow_curvatureDerivativeEnergy F 0
  have hN : Qn (Function.uncurry N) (univ ×ˢ Icc 0 b) := by
    have hswap := hE.continuousOn.comp continuous_swap.continuousOn
      (show MapsTo Prod.swap (univ ×ˢ Icc 0 b) (Icc 0 T ×ˢ univ) from
        fun _ hp => ⟨hsub hp.2, mem_univ _⟩)
    apply hswap.sqrt.congr
    intro p _
    exact (Real.sqrt_sq (hnonneg p.1 p.2)).symm
  have htime (q : M) : Qw ℝ ∞ (fun t => N q t ^ 2) (Icc 0 T) :=
    jAS F q
  have oD (t : ℝ) : Qo (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun q => N q t ^ 2) := by
    have hnorm : Qo (𝓡 n) 𝓘(ℝ, ℝ) ∞
        (fun q => ((F.connection t).aah 0 q) ^ 2) :=
      M04.contMDiff_tensorNorm_sq (F.metric t)
        (M04.isSmoothCovariantTensor_riemannEvaluation (F.connection t))
    simpa only [aO.aXU] using hnorm
  have hbound := Poincare.acI.yq9
    (N := N) (D := fun q t => derivWithin (fun s => N q s ^ 2) (Icc 0 T) t)
    (by norm_num : (0 : ℝ) < 16) hb hbC hN (fun q t _ => hnonneg q t)
    (fun q t ht =>
      (((htime q).differentiableOn (by simp)) t (hsub ⟨ht.1.le, ht.2⟩)).hasDerivWithinAt.mono hsub)
    (fun q t ht hmax => by
      have htT := hsub ⟨ht.1.le, ht.2⟩
      have lk9 : IsLocalMax (fun z => N z t ^ 2) q :=
        Filter.Eventually.of_forall (fun z =>
          pow_le_pow_left₀ (hnonneg z t) (hmax z) 2)
      have ab7 := M04.laplacian_nonpos_of_isLocalMax (F.connection t)
        (oD t).contMDiffAt lk9
      have alz := idq F htT q
      change derivWithin (fun s => N q s ^ 2) (Icc 0 T) t ≤
        (F.connection t).laplacian (fun z => N z t ^ 2) q + 16 * N q t ^ 3 at alz
      linarith) oC
  intro t ht q
  exact hbound q t ht
end PoincareMT.M45
end
section
open scoped Manifold ContDiff ENNReal Topology
universe u
namespace PoincareMT.adY
noncomputable def ddq (g₀ : k5) (L a : ℝ)
    [Nonempty (azR.{u} g₀ L)] : cZ → azR.{u} g₀ L :=
  fun p => bcF g₀ L (a • p)
noncomputable def gG4 (g₀ : k5) (L a : ℝ) :
    azR.{u} g₀ L → cZ :=
  fun y => a⁻¹ • asw g₀ L y
theorem lVc (g₀ : k5)
    {L a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    (aSS : a * auy g₀ R ≤ auy g₀ L)
    {p : cZ} (hp : p ∈ g₀.metric.ball 0 R) :
    a • p ∈ Metric.ball 0 (auy g₀ L) := by
  rw [bf2 g₀ hR, Metric.mem_ball, dist_zero_right] at hp
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
  exact (mul_lt_mul_of_pos_left hp ha).trans_le aSS
theorem pD3 (g₀ : k5)
    {L a R : ℝ} [Nonempty (azR.{u} g₀ L)] (ha : 0 < a) (hR : 0 < R)
    (aSS : a * auy g₀ R ≤ auy g₀ L)
    {p : cZ} (hp : p ∈ g₀.metric.ball 0 R) :
    asw g₀ L (ddq g₀ L a p) = a • p :=
  dUt g₀ L (lVc g₀ ha hR aSS hp)
theorem xkD (g₀ : k5)
    {L a R : ℝ} [Nonempty (azR.{u} g₀ L)] (ha : 0 < a) (hR : 0 < R)
    (aSS : a * auy g₀ R ≤ auy g₀ L) :
    Set.LeftInvOn (gG4 g₀ L a) (ddq g₀ L a)
      (g₀.metric.ball 0 R) := by
  intro p hp
  change a⁻¹ • asw g₀ L (ddq g₀ L a p) = p
  rw [pD3 g₀ ha hR aSS hp,
    smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
theorem pD2 (g₀ : k5)
    {L a : ℝ} [Nonempty (azR.{u} g₀ L)] (ha : 0 < a)
    (y : azR.{u} g₀ L) :
    ddq g₀ L a (gG4 g₀ L a y) = y := by
  unfold ddq gG4
  rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  exact gGP g₀ L y
theorem xkA (g₀ : k5)
    {L : ℝ} [Nonempty (azR.{u} g₀ L)] (hL : 0 < L) (a : ℝ) :
    ddq g₀ L a 0 = chF g₀ hL := by
  rw [ddq, smul_zero, lTK g₀ hL]
theorem pD1 (g₀ : k5)
    {L a R : ℝ} [Nonempty (azR.{u} g₀ L)] (ha : 0 < a) (hR : 0 < R)
    (aSS : a * auy g₀ R ≤ auy g₀ L) :
    Qf (𝓡 3) (𝓡 3) ∞ (ddq g₀ L a)
      (g₀.metric.ball 0 R) := by
  have hd : Qo (𝓡 3) (𝓡 3) ∞ (fun p : cZ => a • p) :=
    (contDiff_id.const_smul a).contMDiff
  exact (dEP g₀ L).comp hd.contMDiffOn
    (fun _ hp => lVc g₀ ha hR aSS hp)
theorem xkB (g₀ : k5)
    (L a : ℝ) [Nonempty (azR.{u} g₀ L)] :
    Qo (𝓡 3) (𝓡 3) ∞ (gG4 g₀ L a) := by
  change ContMDiff (𝓡 3) (𝓡 3) ∞
    (fun y : azR.{u} g₀ L => a⁻¹ • asw g₀ L y)
  exact ((contDiff_id.const_smul a⁻¹).contMDiff).comp
    (cbZ g₀ L)
theorem xkG (g₀ : k5)
    {L a R : ℝ} [Nonempty (azR.{u} g₀ L)] (ha : 0 < a) (hR : 0 < R)
    (aSS : a * auy g₀ R ≤ auy g₀ L) :
    ddq g₀ L a '' g₀.metric.ball 0 R =
      {y | ‖asw g₀ L y‖ < a * auy g₀ R} := by
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    change ‖asw g₀ L (ddq g₀ L a p)‖ < _
    rw [pD3 g₀ ha hR aSS hp,
      norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    apply mul_lt_mul_of_pos_left _ ha
    simpa only [bf2 g₀ hR, Metric.mem_ball, dist_zero_right] using hp
  · intro hy
    refine ⟨gG4 g₀ L a y, ?_,
      pD2 g₀ ha y⟩
    rw [bf2 g₀ hR, Metric.mem_ball, dist_zero_right]
    change ‖a⁻¹ • asw g₀ L y‖ < auy g₀ R
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha)]
    have h := mul_lt_mul_of_pos_left hy (inv_pos.mpr ha)
    simpa only [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul] using h
theorem xkC (g₀ : k5)
    {L a R : ℝ} [Nonempty (azR.{u} g₀ L)]
    (hL : 0 < L) (ha : 0 < a) (hR : 0 < R)
    (aSS : a * auy g₀ R ≤ auy g₀ L)
    (h : RiemannianMetric 3 (azR.{u} g₀ L)) {scale beta : ℝ}
    (jg : 0 < scale) (aam : 0 < beta)
    (hbound : ∀ y : azR.{u} g₀ L,
      ENNReal.ofReal (Real.sqrt beta * scale * acJ g₀
        ‖asw g₀ L y‖) ≤ h.edist (chF g₀ hL) y)
    (aMU : R ≤ Real.sqrt beta * acJ g₀ (a * auy g₀ R)) :
    h.ball (chF g₀ hL) (scale * R) ⊆
      ddq g₀ L a '' g₀.metric.ball 0 R := by
  intro y hy
  rw [xkG g₀ ha hR aSS]
  change ‖asw g₀ L y‖ < a * auy g₀ R
  have hdist : Real.sqrt beta * scale * acJ g₀
      ‖asw g₀ L y‖ < scale * R := by
    apply (ENNReal.ofReal_lt_ofReal_iff (mul_pos jg hR)).mp
    exact (hbound y).trans_lt hy
  have yT : 0 < Real.sqrt beta := Real.sqrt_pos.mpr aam
  apply (aRr g₀).lt_iff_lt.mp
  have hrad : Real.sqrt beta * acJ g₀ ‖asw g₀ L y‖ < R := by
    apply (mul_lt_mul_iff_right₀ jg).mp
    nlinarith only [hdist]
  exact (mul_lt_mul_iff_right₀ yT).mp (by
    nlinarith only [hrad, aMU])
theorem xkE (g₀ : k5)
    {L a R : ℝ} [Nonempty (azR.{u} g₀ L)] (ha : 0 < a) (hR : 0 < R)
    (aSS : a * auy g₀ R ≤ auy g₀ L)
    (h : RiemannianMetric 3 (azR.{u} g₀ L)) (i j : Fin 3) :
    Qw ℝ ∞ (bd6 h (ddq g₀ L a) i j)
      (g₀.metric.ball 0 R) := by
  intro p hp
  have hopen : IsOpen (g₀.metric.ball 0 R) := by
    rw [bf2 g₀ hR]
    exact Metric.isOpen_ball
  have hc := h.aii
    ((pD1 g₀ ha hR aSS p hp).contMDiffAt
      (hopen.mem_nhds hp))
  exact ((hc.clm_apply contDiffAt_const).clm_apply contDiffAt_const).contDiffWithinAt
end PoincareMT.adY
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle ENNReal Topology BigOperators
universe u
namespace PoincareMT
namespace apt
variable {F : uO.{u}} {T epsilon delta : ℝ}
  {E : awo F T}
noncomputable def ba1 (H : apt E epsilon)
    (hed : epsilon ≤ delta) : apt E delta where
  carrier := H.carrier
  coordinate := H.coordinate
  parameterization := H.parameterization
  aLn := H.aLn
  collar := H.collar
  bm3 := H.bm3
  chV := H.chV
  ecQ := H.ecQ
  proper := H.proper
  aa4 := H.aa4
  cKb := H.cKb
  tZ := by
    obtain ⟨N, hN⟩ := H.tZ
    exact ⟨N.ba1 hed, hN⟩
  cKc := by
    intro x hx
    obtain ⟨N, hN⟩ := H.cKc x hx
    exact ⟨N.ba1 hed, hN⟩
@[simp] theorem pOT (H : apt E epsilon)
    (hed : epsilon ≤ delta) : (H.ba1 hed).carrier = H.carrier := rfl
@[simp] theorem afj9 (H : apt E epsilon)
    (hed : epsilon ≤ delta) :
    (H.ba1 hed).aa4 = H.aa4 := rfl
@[simp] theorem xRv (H : apt E epsilon)
    (hed : epsilon ≤ delta) :
    (H.ba1 hed).parameterization = H.parameterization := rfl
end apt
namespace fYM
variable {F : uO.{u}} {T epsilon delta : ℝ}
  {E : awo F T}
noncomputable def ba1 (H : fYM E epsilon)
    (hed : epsilon ≤ delta) : fYM E delta where
  basepoint := H.basepoint
  carrier := H.carrier
  arX := H.arX
  coordinate := H.coordinate
  parameterization := H.parameterization
  aLn := H.aLn
  chV := H.chV
  ecQ := H.ecQ
  cKc := by
    intro x hx
    obtain ⟨N, hN⟩ := H.cKc x hx
    exact ⟨N.ba1 hed, hN⟩
@[simp] theorem xRw (H : fYM E epsilon)
    (hed : epsilon ≤ delta) : (H.ba1 hed).basepoint = H.basepoint := rfl
@[simp] theorem pOT (H : fYM E epsilon)
    (hed : epsilon ≤ delta) : (H.ba1 hed).carrier = H.carrier := rfl
@[simp] theorem xRv (H : fYM E epsilon)
    (hed : epsilon ≤ delta) :
    (H.ba1 hed).parameterization = H.parameterization := rfl
end fYM
namespace amn
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} {epsilon delta : ℝ}
noncomputable def ba1 (N : amn g epsilon)
    (hed : epsilon ≤ delta) : amn g delta where
  epsilon_pos := N.epsilon_pos.trans_le hed
  basepoint := N.basepoint
  carrier := N.carrier
  arX := N.arX
  compact := N.compact
  model := N.model
  bSX := N.bSX
  ctt := N.ctt
  afY := N.afY
  aCP := N.aCP
  bPl := N.bPl
  forward := N.forward
  inverse := N.inverse
  bPm := N.bPm
  az5 := N.az5
  aa6 := N.aa6
  yF := N.yF
  tA := N.tA
  z7 := N.z7
  scale := N.scale
  iO := N.iO
  aj0 := by
    obtain ⟨b, hb, hbound⟩ := N.aj0
    refine ⟨b, hb.trans_le (pow_le_pow_left₀ N.epsilon_pos.le hed 2), ?_⟩
    intro x
    have horder : ⌊delta⁻¹⌋₊ ≤ ⌊epsilon⁻¹⌋₊ :=
      Nat.floor_mono ((inv_le_inv₀ (N.epsilon_pos.trans_le hed) N.epsilon_pos).2 hed)
    apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.add_le_add_right horder 1))
      (fun _ _ _ => sq_nonneg _))
    exact hbound x
@[simp] theorem xRw (N : amn g epsilon)
    (hed : epsilon ≤ delta) : (N.ba1 hed).basepoint = N.basepoint := rfl
@[simp] theorem pOT (N : amn g epsilon)
    (hed : epsilon ≤ delta) : (N.ba1 hed).carrier = N.carrier := rfl
@[simp] theorem xRx (N : amn g epsilon)
    (hed : epsilon ≤ delta) : (N.ba1 hed).scale = N.scale := rfl
end amn
end PoincareMT
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.M32
private noncomputable def l3x
    {F : uO.{u}} {C : l5.{u}}
    {a q q' : ℝ} {I : Set ℝ} {U : Set C.carrier}
    (d : abI F C a q I U) (h : q = q') :
    abI F C a q' I U := h ▸ d
private theorem pQg
    {F : uO.{u}} {C : l5.{u}}
    {a q q' : ℝ} {I : Set ℝ} {U : Set C.carrier}
    (d : abI F C a q I U) (h : q = q')
    (s : ℝ) (hs : s ∈ I) (x : C.carrier) :
    (l3x d h).aaF s hs x = d.aaF s hs x := by
  cases h
  rfl
private theorem xUw
    {F : uO.{u}} {C : l5.{u}}
    {a q q' : ℝ} {I : Set ℝ} {U : Set C.carrier}
    (d : abI F C a q I U) (h : q = q')
    (Φ : e8 → C.carrier) :
    avJ (l3x d h) Φ =
      avJ d Φ := by
  cases h
  rfl
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem xUv
    {S : aew.{u}} {J : Set ℝ}
    (G : ab9 S J)
    (Φ : Diffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
      e8 G.limit.rS.carrier ∞)
    (q : aZ) (hcenter : Φ (q, 0) = G.limit.base)
    {delta : ℝ} (hdelta : 0 < delta) (k : ℕ)
    (oD : Φ '' (univ ×ˢ Ioo (-delta⁻¹) delta⁻¹) ⊆ G.exhaustion.space k)
    (hI : Ioc (-1 : ℝ) 0 ⊆ Icc (-G.exhaustion.time k) 0)
    (lZ : aiP delta (Ioc (-1 : ℝ) 0)
      (avJ (G.embedding k) Φ)) :
    ∃ N : zS (S.flow (G.subsequence k))
        (S.base (G.subsequence k)).1 delta,
      N.center = (S.base (G.subsequence k)).2 ∧
      N.scale = S.scale (G.subsequence k) ^ (-1 / 2 : ℝ) ∧
      N.carrier = aYe G k ''
        (Φ '' (univ ×ˢ Ioo (-delta⁻¹) delta⁻¹)) ∧
      N.cO = aYe G k ∘ Φ ∧
      N.dD = Φ.symm ∘ (aYe G k).symm ∧
      N.lK = (aYe G k ∘ Φ) ''
        (univ ×ˢ ({0} : Set ℝ)) ∧
      ∀ s (hs : s ∈ Ioc (-1 : ℝ) 0) y, y ∈ N.carrier →
        N.alC.aaF s hs y =
          (G.embedding k).aaF s (hI hs) ((aYe G k).symm y) := by
  let E := aYe G k
  let V := Φ '' (univ ×ˢ Ioo (-delta⁻¹) delta⁻¹)
  let W := E '' V
  have hV : IsOpen V := Φ.toHomeomorph.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)
  have hVE : V ⊆ E.source := by
    simpa only [E, eVB] using oD
  have hW : IsOpen W := E.isOpen_image_of_subset_source hV hVE
  have hWE : W ⊆ E.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact E.map_source (hVE hx)
  let e : OpenPartialHomeomorph G.limit.rS.carrier
      ((S.flow (G.subsequence k)).slice (S.base (G.subsequence k)).1).carrier := {
    toFun := E
    invFun := E.symm
    source := V
    target := W
    map_source' := fun x hx => mem_image_of_mem E hx
    map_target' := by
      rintro _ ⟨x, hx, rfl⟩
      rw [E.left_inv (hVE hx)]
      exact hx
    left_inv' := fun x hx => E.left_inv (hVE hx)
    right_inv' := fun x hx => E.right_inv (hWE hx)
    open_source := hV
    open_target := hW
    continuousOn_toFun := E.continuousOn_toFun.mono hVE
    continuousOn_invFun := E.continuousOn_invFun.mono hWE }
  have he : Qf (𝓡 3) (𝓡 3) ∞ e V :=
    (l3e G k).mono oD
  have hei : Qf (𝓡 3) (𝓡 3) ∞ e.symm W :=
    (pPM G k).mono hWE
  have hΦV : MapsTo Φ (univ ×ˢ Ioo (-delta⁻¹) delta⁻¹) V :=
    fun x hx => mem_image_of_mem Φ hx
  let coordinate : e8 →
      ((S.flow (G.subsequence k)).slice (S.base (G.subsequence k)).1).carrier := E ∘ Φ
  let inverse := Φ.symm ∘ E.symm
  have apV : Qf ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ coordinate
      (univ ×ˢ Ioo (-delta⁻¹) delta⁻¹) :=
    he.comp Φ.contMDiff.contMDiffOn hΦV
  have yQ : Qf (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ inverse W :=
    Φ.symm.contMDiff.comp_contMDiffOn hei
  let f : OpenPartialHomeomorph e8
      ((S.flow (G.subsequence k)).slice (S.base (G.subsequence k)).1).carrier := {
    toFun := coordinate
    invFun := inverse
    source := univ ×ˢ Ioo (-delta⁻¹) delta⁻¹
    target := W
    map_source' := fun z hz => mem_image_of_mem E (hΦV hz)
    map_target' := by
      rintro _ ⟨x, ⟨z, hz, rfl⟩, rfl⟩
      change Φ.symm (E.symm (E (Φ z))) ∈ univ ×ˢ Ioo (-delta⁻¹) delta⁻¹
      rw [E.left_inv (hVE (hΦV hz)), Φ.symm_apply_apply]
      exact hz
    left_inv' := by
      intro z hz
      change Φ.symm (E.symm (E (Φ z))) = z
      rw [E.left_inv (hVE (hΦV hz)), Φ.symm_apply_apply]
    right_inv' := by
      intro x hx
      change E (Φ (Φ.symm (E.symm x))) = x
      rw [Φ.apply_symm_apply, E.right_inv (hWE hx)]
    open_source := isOpen_univ.prod isOpen_Ioo
    open_target := hW
    continuousOn_toFun := apV.continuousOn
    continuousOn_invFun := yQ.continuousOn }
  let d := iyH (l3y (G.embedding k) oD) hI
  let c := jVU d e.symm (by rfl) hei he
  have hpoint (s : ℝ) (hs : s ∈ Ioc (-1 : ℝ) 0) (y) :
      c.aaF s hs y = (G.embedding k).aaF s (hI hs) (E.symm y) := rfl
  have hzero (h : (0 : ℝ) ∈ Ioc (-1 : ℝ) 0) (y) (hy : y ∈ W) :
      c.aaF 0 h y =
        (⟨(S.base (G.subsequence k)).1, y⟩ : (S.flow (G.subsequence k)).point) := by
    rw [hpoint, l3g]
    change (⟨(S.base (G.subsequence k)).1, E (E.symm y)⟩ :
      (S.flow (G.subsequence k)).point) = _
    rw [E.right_inv (hWE hy)]
  have mK : aiP delta (Ioc (-1 : ℝ) 0)
      (avJ c coordinate) := by
    apply pQh
      (B' := avJ (G.embedding k) Φ) ?_ lZ
    intro s hs z hz v w
    have hz' : z ∈ univ ×ˢ Ioo (-delta⁻¹) delta⁻¹ := ⟨mem_univ _, hz⟩
    have hΦz : Φ z ∈ e.source := hΦV hz'
    have hcz : coordinate z ∈ e.target := e.map_source hΦz
    have hd := (apV.contMDiffAt
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds hz')).mdifferentiableAt (by simp)
    have hi := (hei.contMDiffAt (hW.mem_nhds hcz)).mdifferentiableAt (by simp)
    have heq : e.symm ∘ coordinate =ᶠ[𝓝 z] Φ := by
      filter_upwards [(isOpen_univ.prod isOpen_Ioo).mem_nhds hz'] with y hy
      exact e.left_inv (hΦV hy)
    have hderiv : (mfderiv (𝓡 3) (𝓡 3) e.symm (coordinate z)).comp
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) coordinate z) =
        mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) Φ z := by
      rw [← mfderiv_comp z hi hd]
      exact heq.mfderiv_eq
    have iyI (v : aiK z) :
        mfderiv (𝓡 3) (𝓡 3) e.symm (coordinate z)
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) coordinate z v) =
          mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) Φ z v :=
      congrArg (fun A => A v) hderiv
    simp only [avJ, dif_pos hs, dif_pos (hI hs)]
    change (jVU d e.symm _ _ _).abL s hs
      (coordinate z) _ _ = _
    rw [xUx d e.symm _ _ _ hV s hs
      (coordinate z) hcz, iyI v, iyI w]
    change d.abL s hs (e.symm (e (Φ z))) _ _ = _
    rw [e.left_inv hΦz]
    rfl
  let scale := S.scale (G.subsequence k) ^ (-1 / 2 : ℝ)
  have hQ : 0 < S.scale (G.subsequence k) := S.aez (G.subsequence k)
  have dlq : 0 < scale := Real.rpow_pos_of_pos hQ _
  have jg : scale⁻¹ ^ 2 = S.scale (G.subsequence k) := by
    have yT : scale = (Real.sqrt (S.scale (G.subsequence k)))⁻¹ := by
      dsimp only [scale]
      rw [neg_div, Real.rpow_neg hQ.le, Real.sqrt_eq_rpow]
    rw [yT, inv_inv, Real.sq_sqrt hQ.le]
  let c' := l3x c jg.symm
  have xUz : aiP delta (Ioc (-1 : ℝ) 0)
      (avJ c' coordinate) := by
    rw [show avJ c' coordinate =
      avJ c coordinate from
      xUw c jg.symm coordinate]
    exact mK
  have aaW : coordinate '' (univ ×ˢ ({0} : Set ℝ)) ⊆ W := by
    rintro _ ⟨z, hz, rfl⟩
    apply f.map_source
    have hpos := inv_pos.mpr hdelta
    exact ⟨mem_univ _, by
      simpa only [mem_singleton_iff.mp hz.2] using
        (show (0 : ℝ) ∈ Ioo (-delta⁻¹) delta⁻¹ from ⟨neg_neg_of_pos hpos, hpos⟩)⟩
  let N : zS (S.flow (G.subsequence k))
      (S.base (G.subsequence k)).1 delta := {
    epsilon_pos := hdelta
    center := (S.base (G.subsequence k)).2
    aiy := hQ
    scale := scale
    iO := dlq
    bII := rfl
    carrier := W
    rO := hW
    coordinate := dS6 f rfl
    cO := coordinate
    cO_eq := pgc f rfl
    acz := apV
    dD := inverse
    aa3 := fun _ hx => (eu3 f rfl hx).2
    dD_left := eR6 f rfl
    dD_right := fun x hx => f.right_inv hx
    afX := yQ
    lK := coordinate '' (univ ×ˢ ({0} : Set ℝ))
    amF := rfl
    aay := by
      refine ⟨(q, 0), ⟨mem_univ _, rfl⟩, ?_⟩
      change E (Φ (q, 0)) = (S.base (G.subsequence k)).2
      rw [hcenter]
      exact l3f G k
    abQ := aaW
    alC := c'
    bWY := fun h x hx =>
      (pQg c jg.symm 0 h x).trans (hzero h x hx)
    aj0 := xUz }
  refine ⟨N, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro s hs y _hy
  exact (pQg c jg.symm s hs y).trans (hpoint s hs y)
end PoincareMT.M32
end
section
open Set
open scoped Manifold ContDiff Topology BigOperators
open Poincare.Geometry.Riemannian.akh
namespace PoincareMT.M32
private noncomputable def iyR (t : ℝ) (B : abl) :
    abl := fun z v w =>
  B z v w - ada t z v w + ada 0 z v w
private theorem l3M (t : ℝ) (B : abl)
    (q : aZ) (y : n6) (a b : Fin 3) :
    vh (iyR t B)
        (chartAt (Qa ℝ (Fin 2)) q) y a b -
      ab6 0 (chartAt (Qa ℝ (Fin 2)) q) y a b =
    vh B (chartAt (Qa ℝ (Fin 2)) q) y a b -
      ab6 t (chartAt (Qa ℝ (Fin 2)) q) y a b := by
  simp only [ab6, vh, iyR]
  ring
private theorem xWO {t : ℝ} (ht : t < 1)
    (q : aZ) (B : abl) (k : ℕ) :
    abt t (chartAt (Qa ℝ (Fin 2)) q) B k =
      abt 0 (chartAt (Qa ℝ (Fin 2)) q)
        (iyR t B) k := by
  induction k with
  | zero =>
    funext y a
    exact (l3M t B q y (a 0) (a 1)).symm
  | succ k ih =>
    funext y a
    simp only [abt, awk, ih,
      pPZ ht]
private theorem xWP {t : ℝ} (ht : t ≤ 0)
    {r : ℕ} (q : aZ) (z : ℝ) (T : (Fin r → Fin 3) → ℝ) :
    akP t (chartAt (Qa ℝ (Fin 2)) q) (0, z) T ≤
      akP 0 (chartAt (Qa ℝ (Fin 2)) q) (0, z) T := by
  have hden : 0 < 2 * (1 - t) := by linarith
  have hInv : (2 * (1 - t))⁻¹ ≤ (2 : ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) (by linarith)
  have aiL (i : Fin 3) :
      0 ≤ (![(2 * (1 - t))⁻¹, (2 * (1 - t))⁻¹, 1] : Fin 3 → ℝ) i ∧
      (![(2 * (1 - t))⁻¹, (2 * (1 - t))⁻¹, 1] : Fin 3 → ℝ) i ≤
        (![(2 * (1 - (0 : ℝ)))⁻¹, (2 * (1 - (0 : ℝ)))⁻¹, 1] : Fin 3 → ℝ) i := by
    fin_cases i <;> dsimp
    · exact ⟨inv_nonneg.mpr hden.le, by simpa using hInv⟩
    · exact ⟨inv_nonneg.mpr hden.le, by simpa using hInv⟩
    · exact ⟨zero_le_one, le_rfl⟩
  rw [dEi (lt_of_le_of_lt ht zero_lt_one),
    dEi (by norm_num : (0 : ℝ) < 1)]
  apply Finset.sum_le_sum
  intro a _
  exact mul_le_mul_of_nonneg_right
    (Finset.prod_le_prod (fun i _ => (aiL (a i)).1) (fun i _ => (aiL (a i)).2))
    (sq_nonneg (T a))
private theorem xWQ {t : ℝ} (ht : t ≤ 0)
    (B : abl) (m : ℕ) (z : e8) :
    ah1 t B m z ≤
      ah1 0 (iyR t B) m z := by
  simp only [ah1, aLa]
  apply Finset.sum_le_sum
  intro k _
  rw [xWO (lt_of_le_of_lt ht zero_lt_one)]
  exact xWP ht _ _ _
theorem xWM (R : ℝ) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ), t ∈ Icc (-1) 0 →
      ∀ (B : abl) (z : e8), z.2 ∈ Icc (-R) R →
      ∀ A : ℝ, 0 ≤ A →
      (∀ a b : Fin 3, Qh ℝ ∞ (fun y =>
        vh B (chartAt (Qa ℝ (Fin 2)) z.1) y a b -
          ab6 t (chartAt (Qa ℝ (Fin 2)) z.1) y a b) (0, z.2)) →
      (∀ j, j ≤ m → ∀ a b : Fin 3,
        ‖iteratedFDeriv ℝ j (fun y =>
          vh B (chartAt (Qa ℝ (Fin 2)) z.1) y a b -
            ab6 t (chartAt (Qa ℝ (Fin 2)) z.1) y a b) (0, z.2)‖ ≤ A) →
      ah1 t B m z ≤ C * A ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := pgl
    (isCompact_Icc : Qi (Icc (-R) R)) m
  refine ⟨C, hC, ?_⟩
  intro t ht B z hz A hA hs nQ
  apply (xWQ ht.2 B m z).trans
  apply hbound (iyR t B) z hz A hA
  · intro a b
    simpa only [l3M] using hs a b
  · intro j hj a b
    simpa only [l3M] using nQ j hj a b
end PoincareMT.M32
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M32
theorem xYN
    {F : uO.{u}} {T epsilon : ℝ}
    {E : awo F T} (horn : apt E epsilon)
    (K : Set (E.extended.slice T).carrier) (hK : Qi K) :
    ∃ x ∈ horn.carrier \ K, ∃ b : ℝ, 0 ≤ b ∧ b < 1 ∧
      horn.parameterization '' (univ ×ˢ Ioo b 1) ⊆
        connectedComponentIn (horn.carrier \ K) x ∧
      (∀ L : Set (E.extended.slice T).carrier, Qi L →
        ¬ connectedComponentIn (horn.carrier \ K) x ⊆ L) ∧
      (∀ y : (E.extended.slice T).carrier,
        (∀ L : Set (E.extended.slice T).carrier, Qi L →
          ¬ connectedComponentIn (horn.carrier \ K) y ⊆ L) →
        connectedComponentIn (horn.carrier \ K) y =
          connectedComponentIn (horn.carrier \ K) x) := by
  classical
  let : ConnectedSpace aZ := by
    apply isConnected_iff_connectedSpace.mp
    exact isConnected_sphere
      (by rw [← Module.finrank_eq_rank]; norm_num) 0 (by norm_num)
  obtain ⟨b, hb0, hb1, kO⟩ := gI2 horn K hK
  let V := horn.parameterization '' (univ ×ˢ Ioo b 1)
  let P := horn.parameterization '' (univ ×ˢ Icc 0 b)
  have hsub : V ⊆ horn.carrier \ K := by
    rintro _ ⟨⟨s, t⟩, ⟨_, hbt, ht1⟩, rfl⟩
    have hx := (horn.coordinate (s, ⟨t, hb0.trans hbt.le, ht1⟩)).property
    rw [horn.aLn] at hx
    exact ⟨hx, kO s t hbt ht1⟩
  have hV : IsPreconnected V := by
    apply (isPreconnected_univ.prod isPreconnected_Ioo).image
    apply horn.chV.continuousOn.mono
    intro z hz
    exact ⟨hz.1, (neg_lt_zero.mpr horn.bm3).trans_le
      (hb0.trans hz.2.1.le), hz.2.2⟩
  have hP : Qi P := by
    apply (isCompact_univ.prod isCompact_Icc).image_of_continuousOn
    apply horn.chV.continuousOn.mono
    intro z hz
    exact ⟨hz.1, (neg_lt_zero.mpr horn.bm3).trans_le hz.2.1,
      hz.2.2.trans_lt hb1⟩
  have hcover : horn.carrier ⊆ P ∪ V := by
    intro x hx
    let z := horn.coordinate.symm ⟨x, hx⟩
    have hz : horn.parameterization (z.1, (z.2 : ℝ)) = x := by
      rw [← horn.aLn]
      exact congrArg Subtype.val (horn.coordinate.apply_symm_apply ⟨x, hx⟩)
    rcases le_or_gt (z.2 : ℝ) b with hle | hgt
    · exact Or.inl ⟨(z.1, z.2), ⟨mem_univ _, z.2.property.1, hle⟩, hz⟩
    · exact Or.inr ⟨(z.1, z.2), ⟨mem_univ _, hgt, z.2.property.2⟩, hz⟩
  let s : aZ := Classical.choice (inferInstance : Nonempty aZ)
  let x := horn.parameterization (s, (b + 1) / 2)
  have hx : x ∈ V := by
    refine ⟨(s, (b + 1) / 2), ⟨mem_univ _, ?_, ?_⟩, rfl⟩ <;> linarith
  have htail := hV.subset_connectedComponentIn hx hsub
  refine ⟨x, hsub hx, b, hb0, hb1, htail, ?_, ?_⟩
  · intro L hL aor
    exact xYJ horn b hb1 L hL (htail.trans aor)
  · intro y alQ
    by_contra hne
    apply alQ P hP
    intro z hz
    rcases hcover (connectedComponentIn_subset (horn.carrier \ K) y hz).1 with hp | ht
    · exact hp
    · exact False.elim (hne ((connectedComponentIn_eq hz).trans
        (connectedComponentIn_eq (htail ht)).symm))
end PoincareMT.M32
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M32
theorem xYM
    {F : uO.{u}} {T epsilon : ℝ}
    {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
    [T2Space M] [T3Space M] [SecondCountableTopology M]
    {H : zX F T M} (Q : arM H)
    (horn : apt Q.extension epsilon) (rho : ℝ) :
    ∃ b : ℝ, 0 ≤ b ∧ b < 1 ∧
      let P := horn.parameterization '' (univ ×ˢ Icc 0 b)
      IsCompact P ∧ IsConnected P ∧ P ⊆ horn.carrier ∧
        horn.aa4 ⊆ P ∧
        horn.carrier ∩ {x | (Q.extension.extended.connection T).aF x ≤
          rho⁻¹ ^ 2} ⊆ P := by
  let : ConnectedSpace aZ := by
    apply isConnected_iff_connectedSpace.mp
    exact isConnected_sphere
      (by rw [← Module.finrank_eq_rank]; norm_num) 0 (by norm_num)
  obtain ⟨b, hb0, hb1, tW⟩ := pRs Q horn (rho⁻¹ ^ 2)
  have afe : ContinuousOn horn.parameterization (univ ×ˢ Icc 0 b) := by
    apply horn.chV.continuousOn.mono
    intro z hz
    exact ⟨hz.1, (neg_lt_zero.mpr horn.bm3).trans_le hz.2.1,
      hz.2.2.trans_lt hb1⟩
  refine ⟨b, hb0, hb1,
    (isCompact_univ.prod isCompact_Icc).image_of_continuousOn afe,
    (isConnected_univ.prod (isConnected_Icc hb0)).image _ afe, ?_, ?_, ?_⟩
  · rintro _ ⟨⟨s, t⟩, ⟨_, ht0, htb⟩, rfl⟩
    have hx := (horn.coordinate (s, ⟨t, ht0, htb.trans_lt hb1⟩)).property
    rwa [horn.aLn] at hx
  · rw [horn.cKb]
    apply image_mono
    rintro ⟨s, t⟩ ⟨_, ht⟩
    have ht0 : t = 0 := ht
    subst t
    exact ⟨mem_univ _, le_rfl, hb0⟩
  · intro x hx
    let z := horn.coordinate.symm ⟨x, hx.1⟩
    have hz : horn.parameterization (z.1, (z.2 : ℝ)) = x := by
      rw [← horn.aLn]
      exact congrArg Subtype.val (horn.coordinate.apply_symm_apply ⟨x, hx.1⟩)
    have hzb : (z.2 : ℝ) ≤ b := by
      by_contra hnot
      have hh := tW z.1 z.2 (lt_of_not_ge hnot) z.2.property.2
      rw [hz] at hh
      exact hh.not_ge hx.2
    exact ⟨(z.1, z.2), ⟨mem_univ _, z.2.property.1, hzb⟩, hz⟩
end PoincareMT.M32
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M32
variable {F : uO.{u}} {T epsilon delta aNH rho : ℝ}
  {E : awo F T}
  (horn : apt E epsilon) (N : aIR E delta)
  (N' : aIR E aNH)
  (e : (E.extended.slice T).carrier ≃ₜ (E.extended.slice T).carrier)
  (K : Set (E.extended.slice T).carrier) (hK : Qi K)
  (hKH : K ⊆ horn.carrier)
  (hKL : Disjoint K {x | (E.extended.connection T).aF x ≤ rho⁻¹ ^ 2})
  (hfix : ∀ x, x ∉ K → e x = x)
  (aaW : e '' N.lK = N'.lK)
def pQX (aaW : N.lK = N'.lK)
    (cut : bcK horn N rho) : bcK horn N' rho where
  point := cut.point
  bTh := aaW ▸ cut.bTh
  carrier := cut.carrier
  arX := aaW ▸ cut.arX
  cTz := cut.cTz
  ecR := cut.ecR
  dU3 := cut.dU3
  dU4 := cut.dU4
  chb := cut.chb
  ddK := cut.ddK
include e K hK hKH hKL hfix aaW
noncomputable def l3R (cut : bcK horn N rho) :
    bcK horn N' rho := by
  have l3S : ∀ x, x ∉ K → e.symm x = x := by
    intro x hx
    exact e.symm_apply_eq.mpr (hfix x hx).symm
  have hmaps (f : (E.extended.slice T).carrier ≃ₜ (E.extended.slice T).carrier)
      (hf : ∀ x, x ∉ K → f x = x) : MapsTo f horn.carrier horn.carrier := by
    intro x hx
    by_contra hnot
    have nT := hf (f x) (fun hk => hnot (hKH hk))
    have heq : f x = x := f.injective nT
    exact hnot (heq.symm ▸ hx)
  have hH : e '' horn.carrier = horn.carrier := by
    apply Subset.antisymm (image_subset_iff.mpr (hmaps e hfix))
    intro x hx
    exact ⟨e.symm x, hmaps e.symm l3S hx, e.apply_symm_apply x⟩
  have hdiff : e '' (horn.carrier \ N.lK) =
      horn.carrier \ N'.lK := by
    rw [image_sdiff e.injective, hH, aaW]
  let b := Classical.choose (gI2 horn K hK)
  have hb1 : b < 1 := (Classical.choose_spec (gI2 horn K hK)).2.1
  have hb : ∀ s : aZ, ∀ t : ℝ, b < t → t < 1 →
      horn.parameterization (s, t) ∉ K :=
    (Classical.choose_spec (gI2 horn K hK)).2.2
  exact {
    point := e cut.point
    bTh := hdiff ▸ mem_image_of_mem e cut.bTh
    carrier := e '' cut.carrier
    arX := by
      rw [cut.arX, e.image_connectedComponentIn cut.bTh, hdiff]
    cTz := max cut.cTz b
    ecR := cut.ecR.trans (le_max_left _ _)
    dU3 := max_lt cut.dU3 hb1
    dU4 := by
      rintro x ⟨⟨s, t⟩, ⟨_, ht, ht1⟩, rfl⟩
      have j8 := cut.dU4
        ⟨(s, t), ⟨mem_univ _, (le_max_left _ _).trans_lt ht, ht1⟩, rfl⟩
      exact ⟨horn.parameterization (s, t), j8,
        hfix _ (hb s t ((le_max_right _ _).trans_lt ht) ht1)⟩
    chb := by
      intro A hA hsub
      apply cut.chb (e.symm '' A) (hA.image e.symm.continuous)
      intro x hx
      exact ⟨e x, hsub ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩
    ddK := disjoint_left.mpr (by
      rintro y ⟨x, hx, rfl⟩ hy
      have nT := hfix (e x) (fun hk => disjoint_left.mp hKL hk hy)
      have heq : e x = x := e.injective nT
      exact disjoint_left.mp cut.ddK hx (heq ▸ hy)) }
@[simp] theorem afkr (cut : bcK horn N rho) :
    (l3R horn N N' e K hK hKH hKL hfix aaW cut).carrier =
      e '' cut.carrier := rfl
theorem xW8 :
    Nonempty (bcK horn N rho) ↔ Nonempty (bcK horn N' rho) := by
  constructor
  · rintro ⟨cut⟩
    exact ⟨l3R horn N N' e K hK hKH hKL hfix aaW cut⟩
  · rintro ⟨cut⟩
    have l3S : ∀ x, x ∉ K → e.symm x = x := by
      intro x hx
      exact e.symm_apply_eq.mpr (hfix x hx).symm
    have iyW : e.symm '' N'.lK = N.lK := by
      rw [← aaW, e.image_symm, e.preimage_image]
    exact ⟨l3R horn N' N e.symm K hK hKH hKL l3S iyW cut⟩
end PoincareMT.M32
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M32
theorem l3P
    {F : uO.{u}} {T epsilon rho sigma : ℝ}
    {E : awo F T} {horn : apt E epsilon}
    (hr : 0 < rho) (hrs : rho ≤ sigma) (hb : cJ9 horn sigma) :
    cJ9 horn rho := by
  intro x hx
  exact (hb x hx).trans (pow_le_pow_left₀ (inv_nonneg.mpr (hr.trans_le hrs).le)
    ((inv_le_inv₀ (hr.trans_le hrs) hr).2 hrs) 2)
def iyU (epsilon C a1Z rho delta a : ℝ) : Prop :=
  a ≤ min (rho * delta) (rho / (2 * C)) ∧
    ∀ {F : uO.{u}} {T : ℝ}
      {M : Type u} [Qb M]
      [Qd (Qa ℝ (Fin 3)) M]
      [Qe (𝓡 3) ∞ M] [Qk M] [Qq M]
      [T2Space M] [T3Space M] [SecondCountableTopology M],
      ∀ H : zX F T M,
        rho < H.r₀ → H.epsilon = epsilon → H.constant = C →
        H.awW = a1Z →
        ∀ Q : arM H,
          ∀ horn : apt Q.extension (anJ * H.epsilon),
            cJ9 horn (rho / (2 * H.constant)) →
              Nonempty (fnN Q.extension
                (anJ * H.epsilon) H.constant rho delta horn a)
def jV6
    (epsilon C a1Z r₀ rho delta a : ℝ) : Prop :=
  a ≤ min (rho * delta) (rho / (2 * C)) ∧
    ∀ {F : uO.{u}} {T : ℝ}
      {M : Type u} [Qb M]
      [Qd (Qa ℝ (Fin 3)) M]
      [Qe (𝓡 3) ∞ M] [Qk M] [Qq M]
      [T2Space M] [T3Space M] [SecondCountableTopology M],
      ∀ H : zX F T M,
        H.r₀ = r₀ → H.epsilon = epsilon → H.constant = C →
        H.awW = a1Z →
        ∀ Q : arM H,
          ∀ horn : apt Q.extension (anJ * H.epsilon),
            cJ9 horn (rho / (2 * H.constant)) →
              Nonempty (fnN Q.extension
                (anJ * H.epsilon) H.constant rho delta horn a)
theorem xW2
    {epsilon C a1Z rho sigma delta eta a : ℝ}
    (hC : 0 < C) (hr : 0 < rho) (hd : 0 < delta)
    (hrs : rho ≤ sigma) (hde : delta ≤ eta)
    (G : iyU.{u} epsilon C a1Z rho delta a) :
    iyU.{u} epsilon C a1Z sigma eta a := by
  refine ⟨G.1.trans (min_le_min
    (mul_le_mul hrs hde hd.le (hr.trans_le hrs).le)
    (div_le_div_of_nonneg_right hrs (by positivity))), ?_⟩
  intro F T M _ _ _ _ _ _ _ _ H hs he hconstant aVy Q horn hb
  have hden : 0 < 2 * H.constant := mul_pos (by norm_num) H.an2
  have j8 : rho / (2 * H.constant) ≤ sigma / (2 * H.constant) :=
    div_le_div_of_nonneg_right hrs hden.le
  obtain ⟨D⟩ := G.2 H (hrs.trans_lt hs) he hconstant aVy Q horn
    (l3P (div_pos hr hden) j8 hb)
  exact ⟨jV5 D H.an2 hr hrs hd hde⟩
theorem xW3
    {epsilon C a1Z : ℝ} (hC : 0 < C)
    (hlocal : ∀ rho delta : ℝ, 0 < rho → 0 < delta →
      ∃ b : ℝ, 0 < b ∧ ∀ a : ℝ, 0 < a → a ≤ b →
        iyU.{u} epsilon C a1Z rho delta a) :
    Nonempty (c2Z.{u} epsilon C a1Z) := by
  obtain ⟨h, hpos, kG7, xW4, adX⟩ := xW5
    (iyU.{u} epsilon C a1Z)
    (fun hr hd hrs hde G => xW2 hC hr hd hrs hde G) hlocal
  refine ⟨{
    h := h
    h_pos := hpos
    h_le := ?_
    fT5 := fun delta _ => (kG7 delta).monotoneOn _
    fT4 := fun rho _ => (xW4 rho).monotoneOn _
    ecS := ?_
    gIM := fun rho delta a hr hd ha hab => (adX rho delta a hr hd ha hab).2 }⟩
  · intro rho delta hr hd
    exact (adX rho delta (h rho delta) hr hd (hpos rho delta hr hd) le_rfl).1.trans
      (min_le_left _ _)
  · intro rho delta hr hd
    exact (adX rho delta (h rho delta) hr hd (hpos rho delta hr hd) le_rfl).1.trans
      (min_le_right _ _)
theorem xW6
    {epsilon C a1Z : ℝ} (hC : 0 < C)
    (hlocal : ∀ r₀ rho delta : ℝ, 0 < r₀ → 0 < rho → rho < r₀ → 0 < delta →
      ∃ b : ℝ, 0 < b ∧ ∀ a : ℝ, 0 < a → a ≤ b →
        jV6.{u} epsilon C a1Z r₀ rho delta a) :
    ∀ rho delta : ℝ, 0 < rho → 0 < delta →
      ∃ b : ℝ, 0 < b ∧ ∀ a : ℝ, 0 < a → a ≤ b →
        iyU.{u} epsilon C a1Z rho delta a := by
  intro rho delta hr hd
  have kF : 0 < rho / 2 := half_pos hr
  have iyV : rho / 2 < rho := half_lt_self hr
  obtain ⟨b, hb, hg⟩ := hlocal rho (rho / 2) delta hr kF iyV hd
  refine ⟨b, hb, ?_⟩
  intro a ha hab
  obtain ⟨hbound, ad5⟩ := hg a ha hab
  refine ⟨hbound.trans (min_le_min
    (mul_le_mul_of_nonneg_right iyV.le hd.le)
    (div_le_div_of_nonneg_right iyV.le (by positivity))), ?_⟩
  intro F T M _ _ _ _ _ _ _ _ H hrH he hconstant aVy Q horn fq
  let H' := H.ecT rho hr hrH.le
  let Q' := Q.ecT rho hr hrH.le
  have hden : 0 < 2 * H.constant := mul_pos (by norm_num) H.an2
  have j8 : (rho / 2) / (2 * H.constant) ≤ rho / (2 * H.constant) :=
    div_le_div_of_nonneg_right iyV.le hden.le
  obtain ⟨D⟩ := ad5 H' rfl he hconstant aVy Q' horn
    (l3P (div_pos kF hden) j8 fq)
  exact ⟨jV5 D H.an2 kF iyV.le hd le_rfl⟩
theorem xW7
    {epsilon C a1Z : ℝ} (hC : 0 < C)
    (hlocal : ∀ r₀ rho delta : ℝ, 0 < r₀ → 0 < rho → rho < r₀ → 0 < delta →
      ∃ b : ℝ, 0 < b ∧ ∀ a : ℝ, 0 < a → a ≤ b →
        jV6.{u} epsilon C a1Z r₀ rho delta a) :
    Nonempty (c2Z.{u} epsilon C a1Z) :=
  xW3 hC
    (xW6 hC hlocal)
end PoincareMT.M32
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M32
theorem xYg {F : uO.{u}}
    {t epsilon : ℝ} (N : zS F t epsilon)
    {q mu : ℝ} (hq : 0 < q) (_hmu : 0 < mu) (fPE : mu < 1) :
    Nonempty (flG F ⟨t, N.center⟩ q
      (mu * q / max q ((F.connection t).aF N.center))) := by
  let R := (F.connection t).aF N.center
  have hR : 0 < R := N.aiy
  have jg : N.scale = (Real.sqrt R)⁻¹ := by
    rw [N.bII, neg_div, Real.rpow_neg N.aiy.le, Real.sqrt_eq_rpow]
  have hr : N.scale⁻¹ ^ 2 = R := by
    rw [jg, inv_inv, Real.sq_sqrt hR.le]
  let e := l3y N.alC
    (singleton_subset_iff.mpr (N.abQ N.aay))
  apply xYf e ordConnected_Ioc
    (show (0 : ℝ) ∈ Ioc (-1) 0 by norm_num)
    (N.bWY _ _ (N.abQ N.aay)) hq
  intro s hs
  rw [hr]
  have hm : 0 < max q R := lt_of_lt_of_le hq (le_max_left _ _)
  have a1V : (mu * q / max q R) * R < q := by
    have hmul : mu * R < max q R :=
      (mul_lt_of_lt_one_left hR fPE).trans_le (le_max_right _ _)
    calc
      (mu * q / max q R) * R = (mu * R / max q R) * q := by ring
      _ < 1 * q := mul_lt_mul_of_pos_right ((div_lt_iff₀ hm).mpr (by simpa using hmul)) hq
      _ = q := one_mul q
  refine ⟨(lt_div_iff₀ hq).mpr ?_, div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg hs.2 hR.le) hq.le⟩
  have nW := mul_le_mul_of_nonneg_right hs.1 hR.le
  dsimp only [R] at a1V nW ⊢
  linarith
theorem xXv
    (S : aew.{u}) {mu epsilon : ℝ}
    (hmu : 0 < mu) (fPE : mu < 1)
    (aHH : ∀ A : ℝ, 0 < A → ∀ᶠ k : ℕ in Filter.atTop,
      ∀ x ∈ S.aj2 k A,
        ∃ N : zS (S.flow k) (S.base k).1 epsilon, N.center = x) :
    irz S mu := by
  intro A hA
  filter_upwards [aHH A hA] with k hk
  intro x hx
  obtain ⟨N, rfl⟩ := hk x hx
  exact xYg N (S.aez k) hmu fPE
end PoincareMT.M32
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
theorem zS.ctY
    {F : uO.{u}} {t epsilon : ℝ}
    (N : zS F t epsilon) : Qi N.lK := by
  let z0 : Ioo (-epsilon⁻¹) epsilon⁻¹ :=
    ⟨0, neg_lt_zero.mpr (inv_pos.mpr N.epsilon_pos), inv_pos.mpr N.epsilon_pos⟩
  let f : aZ → (F.slice t).carrier := fun s => N.coordinate (s, z0)
  have hf : Qt f := continuous_subtype_val.comp
    (N.coordinate.continuous.comp (continuous_id.prodMk continuous_const))
  have heq : range f = N.lK := by
    rw [N.amF]
    ext x
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨(s, 0), ⟨mem_univ _, rfl⟩, (N.cO_eq (s, z0)).symm⟩
    · rintro ⟨⟨s, a⟩, ⟨_, ha⟩, rfl⟩
      have ha0 : a = 0 := ha
      subst a
      exact ⟨s, N.cO_eq (s, z0)⟩
  rw [← heq]
  exact isCompact_range hf
namespace apt
variable {F : uO.{u}} {T epsilon : ℝ}
  {E : awo F T}
def jVE (horn : apt E epsilon) (b : ℝ) :
    Set (E.extended.slice T).carrier :=
  horn.parameterization '' (univ ×ˢ Icc 0 b)
theorem jVF (horn : apt E epsilon)
    {b : ℝ} (hb1 : b < 1) : Qi (horn.jVE b) := by
  apply (isCompact_univ.prod isCompact_Icc).image_of_continuousOn
  apply horn.chV.continuousOn.mono
  intro z hz
  exact ⟨hz.1, (neg_lt_zero.mpr horn.bm3).trans_le hz.2.1,
    hz.2.2.trans_lt hb1⟩
theorem l2R (horn : apt E epsilon) (b : ℝ) :
    horn.carrier ⊆ horn.jVE b ∪ horn.fnQ b := by
  intro x hx
  let z := horn.coordinate.symm ⟨x, hx⟩
  have hz : horn.parameterization (z.1, (z.2 : ℝ)) = x :=
    horn.jVD ⟨x, hx⟩
  rcases le_or_gt (z.2 : ℝ) b with hle | hgt
  · exact Or.inl ⟨(z.1, z.2), ⟨mem_univ _, z.2.property.1, hle⟩, hz⟩
  · exact Or.inr ⟨(z.1, z.2), ⟨mem_univ _, hgt, z.2.property.2⟩, hz⟩
theorem l2S (horn : apt E epsilon)
    (K : Set (E.extended.slice T).carrier) (hK : Qi K) :
    ∃ x ∈ horn.carrier \ K, ∃ b : ℝ, 0 ≤ b ∧ b < 1 ∧
      horn.fnQ b ⊆ connectedComponentIn (horn.carrier \ K) x ∧
      (∀ L : Set (E.extended.slice T).carrier, Qi L →
        ¬ connectedComponentIn (horn.carrier \ K) x ⊆ L) ∧
      (∀ y : (E.extended.slice T).carrier,
        (∀ L : Set (E.extended.slice T).carrier, Qi L →
          ¬ connectedComponentIn (horn.carrier \ K) y ⊆ L) →
        connectedComponentIn (horn.carrier \ K) y =
          connectedComponentIn (horn.carrier \ K) x) := by
  obtain ⟨b, hb0, hb1, kO⟩ := horn.pOZ K hK
  have hsub : horn.fnQ b ⊆ horn.carrier \ K := by
    intro x hx
    refine ⟨horn.xRI hb0 hx, ?_⟩
    obtain ⟨⟨s, t⟩, ⟨_, ht, ht1⟩, rfl⟩ := hx
    exact kO s t ht ht1
  let s : aZ := Classical.choice (inferInstance : Nonempty aZ)
  let x := horn.parameterization (s, (b + 1) / 2)
  have hx : x ∈ horn.fnQ b := by
    refine ⟨(s, (b + 1) / 2), ⟨mem_univ _, ?_, ?_⟩, rfl⟩ <;> linarith
  have htail := (horn.xRJ hb0).subset_connectedComponentIn hx hsub
  refine ⟨x, hsub hx, b, hb0, hb1, htail, ?_, ?_⟩
  · intro L hL aor
    exact horn.xRK b hb1 L hL (htail.trans aor)
  · intro y alQ
    by_contra hne
    apply alQ (horn.jVE b) (horn.jVF hb1)
    intro z hz
    rcases horn.l2R b
      (connectedComponentIn_subset (horn.carrier \ K) y hz).1 with hp | ht
    · exact hp
    · exact False.elim (hne ((connectedComponentIn_eq hz).trans
        (connectedComponentIn_eq (htail ht)).symm))
end apt
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff Bundle Topology BigOperators InnerProductSpace
noncomputable section
namespace PoincareMT.aho
def dFz (A B : ℝ) (p : n6)
    (i j : Fin 3) : ℝ :=
  A * bUa p * ⟪(oK i).1,
    (oK j).1⟫_ℝ +
    B * ((oK i).2 * (oK j).2)
theorem x5M (A B : ℝ) (p : n6)
    (i j : Fin 3) :
    fderiv ℝ (fun p => dFz A B p i j) p =
      (A * ⟪(oK i).1,
        (oK j).1⟫_ℝ) • fderiv ℝ bUa p := by
  have heq : (fun p => dFz A B p i j) =
      fun p => (A * ⟪(oK i).1,
        (oK j).1⟫_ℝ) * bUa p +
        B * ((oK i).2 * (oK j).2) := by
    funext p
    dsimp only [dFz]
    ring
  rw [heq, fderiv_add_const,
    fderiv_const_mul (pTJ.differentiable (by simp) p)]
private theorem x5N {u : ℝ} (hu : u ≠ 1)
    (q : aZ) (A B : ℝ) (p : n6) (i j k : Fin 3) :
    awk u (chartAt (Qa ℝ (Fin 2)) q)
      (fun p (a : Fin 2 → Fin 3) => dFz A B p (a 0) (a 1))
      p ![i, j, k] = 0 := by
  have hp : bUa p ≠ 0 := (gJl p).ne'
  simp only [awk, jWL hu]
  change (fderiv ℝ (fun r => dFz A B r j k) p)
    (oK i) - _ = 0
  rw [x5M]
  simp only [akc, l5y]
  rw [izD (by norm_num : (0 : ℝ) ≠ 1)]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [Fin.sum_univ_two, Fin.sum_univ_three, Matrix.diagonal, cvh, dFz,
      oK, EuclideanSpace.inner_single_left, izE]
    <;> field_simp <;> ring
theorem x5O {u : ℝ} (hu : u ≠ 1)
    (q : aZ) (A B : ℝ) (p : n6) (a : Fin 3 → Fin 3) :
    awk u (chartAt (Qa ℝ (Fin 2)) q)
      (fun p (a : Fin 2 → Fin 3) => dFz A B p (a 0) (a 1)) p a = 0 := by
  have ha : a = ![a 0, a 1, a 2] := by
    ext i
    fin_cases i <;> rfl
  rw [ha]
  exact x5N hu q A B p _ _ _
theorem pTB (u v c : ℝ) (q : aZ)
    (p : n6) (a : Fin 2 → Fin 3) :
    abt u (chartAt (Qa ℝ (Fin 2)) q)
      (fun z x y => c * ada v z x y) 0 p a =
      dFz (2 * c * (1 - v) - 2 * (1 - u)) (c - 1) p (a 0) (a 1) := by
  change c * ab6 v (chartAt (EuclideanSpace ℝ (Fin 2)) q) p (a 0) (a 1) -
    ab6 u (chartAt (Qa ℝ (Fin 2)) q) p (a 0) (a 1) = _
  rw [bS4, bS4]
  dsimp only [dFz, bUa]
  ring
theorem x5z {u : ℝ} (hu : u ≠ 1)
    (v c : ℝ) (q : aZ) (k : ℕ)
    (p : n6) (a : Fin (2 + (k + 1)) → Fin 3) :
    abt u (chartAt (Qa ℝ (Fin 2)) q)
      (fun z x y => c * ada v z x y) (k + 1) p a = 0 := by
  induction k generalizing p with
  | zero =>
      change awk u _
        (abt u _ _ 0) p a = 0
      have heq := funext fun p => funext fun a => pTB u v c q p a
      rw [heq]
      exact x5O hu q _ _ p a
  | succ k ih =>
      change awk u _
        (abt u _ _ (k + 1)) p a = 0
      have heq : abt u (chartAt (Qa ℝ (Fin 2)) q)
          (fun z x y => c * ada v z x y) (k + 1) = fun _ _ => 0 := by
        funext p a
        exact ih p a
      rw [heq]
      simp [awk]
end PoincareMT.aho
end
end
section
open Set
open scoped ContDiff BigOperators
open Poincare.Analysis.Calculus
namespace PoincareMT.nD
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
theorem irp {u : ℝ} (hu : u < 1)
    (q : aZ) {B : abl} {x : n6}
    (hB : ∀ a b : Fin 3, Qh ℝ ∞ (fun y =>
      vh B (chartAt E₂ q) y a b -
        ab6 u (chartAt E₂ q) y a b) x)
    (k : ℕ) (a : Fin (2 + k) → Fin 3) :
    Qh ℝ ∞ (fun y =>
      abt u (chartAt E₂ q) B k y a) x := by
  induction k with
  | zero => exact hB (a 0) (a 1)
  | succ k ih =>
    exact (((ih (fun i => a i.succ)).fderiv_right (by simp)).clm_apply
        contDiffAt_const).sub
      (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
        (bqS hu q j (a 0) (a i.succ)).contDiffAt.mul
          (ih (Function.update (fun l => a l.succ) i j)))
private theorem wVq
    {u : ℝ} (hu : u < 1) (q : aZ) (B : abl)
    (x : n6) (N : ℕ) {D L A : ℝ}
    (hD : 0 ≤ D) (hL₁ : 1 ≤ L) (hA : 0 ≤ A)
    (hL : (∑ i : Fin 3,
        ‖ContinuousLinearMap.apply ℝ ℝ (oK i)‖) +
      (2 + N : ℕ) * 3 * (2 : ℝ) ^ N * D ≤ L)
    (hΓ : ∀ j ≤ N, ∀ a b d : Fin 3, ‖iteratedFDeriv ℝ j
      (fun y => akc u (chartAt E₂ q) y a b d) x‖ ≤ D)
    (hs : ∀ a b : Fin 3, Qh ℝ ∞ (fun y =>
      vh B (chartAt E₂ q) y a b -
        ab6 u (chartAt E₂ q) y a b) x)
    (hb : ∀ j ≤ N, ∀ a b : Fin 3, ‖iteratedFDeriv ℝ j (fun y =>
      vh B (chartAt E₂ q) y a b -
        ab6 u (chartAt E₂ q) y a b) x‖ ≤ A)
    (k j : ℕ) (hkj : k + j ≤ N) (a : Fin (2 + k) → Fin 3) :
    ‖iteratedFDeriv ℝ j (fun y =>
      abt u (chartAt E₂ q) B k y a) x‖ ≤ L ^ k * A := by
  classical
  have hL₀ : 0 ≤ L := zero_le_one.trans hL₁
  induction k generalizing j with
  | zero =>
    simpa only [abt, pow_zero, one_mul] using
      hb j (by simpa using hkj) (a 0) (a 1)
  | succ k ih =>
    let V : ℝ := ∑ i : Fin 3,
      ‖ContinuousLinearMap.apply ℝ ℝ (oK i)‖
    have hV : 0 ≤ V := Finset.sum_nonneg fun i _ =>
      norm_nonneg (ContinuousLinearMap.apply ℝ ℝ (oK i))
    let T := fun (b : Fin (2 + k) → Fin 3) y =>
      abt u (chartAt E₂ q) B k y b
    have hTs (b : Fin (2 + k) → Fin 3) : Qh ℝ ∞ (T b) x :=
      irp hu q hs k b
    have hTb (l : ℕ) (hl : k + l ≤ N) (b : Fin (2 + k) → Fin 3) :
        ‖iteratedFDeriv ℝ l (T b) x‖ ≤ L ^ k * A := ih l hl b
    let F := fun (i : Fin (2 + k)) (d : Fin 3) y =>
      akc u (chartAt E₂ q) y d (a 0) (a i.succ) *
        T (Function.update (fun l => a l.succ) i d) y
    have hFs (i : Fin (2 + k)) (d : Fin 3) : Qh ℝ ∞ (F i d) x :=
      (bqS hu q d (a 0) (a i.succ)).contDiffAt.mul (hTs _)
    have hFb (i : Fin (2 + k)) (d : Fin 3) :
        ‖iteratedFDeriv ℝ j (F i d) x‖ ≤ (2 : ℝ) ^ N * D * (L ^ k * A) := by
      have hmul := fVJ
        (ContinuousLinearMap.mul ℝ ℝ)
        (bqS hu q d (a 0) (a i.succ)).contDiffAt
        (hTs (Function.update (fun l => a l.succ) i d)) j hD
        (fun l hl => hΓ l (by omega) _ _ _) (fun l hl => hTb l (by omega) _)
      simp only [ContinuousLinearMap.opNorm_mul, one_mul] at hmul
      exact hmul.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (a := (2 : ℝ)) (by norm_num) (by omega : j ≤ N)) hD)
        (mul_nonneg (pow_nonneg hL₀ _) hA))
    have hsum : ‖iteratedFDeriv ℝ j (fun y => ∑ i, ∑ d, F i d y) x‖ ≤
        (2 + N : ℕ) * 3 * ((2 : ℝ) ^ N * D * (L ^ k * A)) := by
      calc
        _ ≤ ∑ i, ‖iteratedFDeriv ℝ j (fun y => ∑ d, F i d y) x‖ :=
          fl1 Finset.univ j
            (fun i _ => (ContDiffAt.sum fun d _ => hFs i d).of_le
              (by exact_mod_cast le_top))
        _ ≤ ∑ i, ∑ d, ‖iteratedFDeriv ℝ j (F i d) x‖ :=
          Finset.sum_le_sum fun i _ => fl1
            Finset.univ j (fun d _ => (hFs i d).of_le (by exact_mod_cast le_top))
        _ ≤ ∑ _i : Fin (2 + k), ∑ _d : Fin 3, (2 : ℝ) ^ N * D * (L ^ k * A) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun d _ => hFb i d
        _ = (2 + k : ℕ) * 3 * ((2 : ℝ) ^ N * D * (L ^ k * A)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ (by norm_num)
          exact_mod_cast (by omega : 2 + k ≤ 2 + N)
    have hd : ‖iteratedFDeriv ℝ j (fun y => fderiv ℝ (T (fun i => a i.succ)) y
        (oK (a 0))) x‖ ≤ V * (L ^ k * A) := by
      apply (pvh j
        ((hTs _).of_le (by exact_mod_cast le_top)) _).trans
      apply mul_le_mul
      · exact Finset.single_le_sum (fun i _ =>
          norm_nonneg (ContinuousLinearMap.apply ℝ ℝ (oK i)))
          (Finset.mem_univ (a 0))
      · exact hTb (j + 1) (by omega) _
      · exact norm_nonneg _
      · exact hV
    have hds := ((hTs (fun i => a i.succ)).fderiv_right (m := ∞) (by simp)).clm_apply
      (contDiffAt_const (c := oK (a 0)))
    have hsub := jPY j
      (f := fun y => fderiv ℝ (T (fun i => a i.succ)) y (oK (a 0)))
      (g := fun y => ∑ i, ∑ d, F i d y)
      (hds.of_le (by exact_mod_cast le_top))
      ((ContDiffAt.sum fun i _ => ContDiffAt.sum fun d _ => hFs i d).of_le
        (by exact_mod_cast le_top))
    apply hsub.trans
    calc
      _ ≤ V * (L ^ k * A) +
          (2 + N : ℕ) * 3 * ((2 : ℝ) ^ N * D * (L ^ k * A)) := add_le_add hd hsum
      _ = (V + (2 + N : ℕ) * 3 * (2 : ℝ) ^ N * D) * (L ^ k * A) := by ring
      _ ≤ L * (L ^ k * A) := mul_le_mul_of_nonneg_right hL (by positivity)
      _ = L ^ (k + 1) * A := by rw [pow_succ]; ring
theorem wVr
    {T : ℝ} (hT : T < 1) {K : Set n6} (hK : Qi K) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc (0 : ℝ) T,
      ∀ (q : aZ) (B : abl) (x : n6),
      x ∈ K → ∀ A : ℝ, 0 ≤ A →
      (∀ a b : Fin 3, Qh ℝ ∞ (fun y =>
        vh B (chartAt E₂ q) y a b -
          ab6 u (chartAt E₂ q) y a b) x) →
      (∀ j ≤ N, ∀ a b : Fin 3, ‖iteratedFDeriv ℝ j (fun y =>
        vh B (chartAt E₂ q) y a b -
          ab6 u (chartAt E₂ q) y a b) x‖ ≤ A) →
      ∀ k ≤ N, ∀ a : Fin (2 + k) → Fin 3,
        |abt u (chartAt E₂ q) B k x a| ≤ C * A := by
  classical
  choose D hD hDb using fun j : Fin (N + 1) =>
    wVs hT hK j
  let D₀ : ℝ := ∑ j : Fin (N + 1), D j
  have hD₀ : 0 ≤ D₀ := Finset.sum_nonneg fun j _ => hD j
  let L : ℝ := max 1 ((∑ i : Fin 3,
    ‖ContinuousLinearMap.apply ℝ ℝ (oK i)‖) +
      (2 + N : ℕ) * 3 * (2 : ℝ) ^ N * D₀)
  have hL₁ : 1 ≤ L := le_max_left _ _
  refine ⟨L ^ N, pow_nonneg (zero_le_one.trans hL₁) _, ?_⟩
  intro u hu q B x hx A hA hs hb k hk a
  have hΓ (j : ℕ) (hj : j ≤ N) (a b d : Fin 3) :
      ‖iteratedFDeriv ℝ j (fun y =>
        akc u (chartAt E₂ q) y a b d) x‖ ≤ D₀ := by
    let l : Fin (N + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
    exact (hDb l u hu q x hx a b d).trans
      (Finset.single_le_sum (fun j _ => hD j) (Finset.mem_univ l))
  have h := wVq (hu.2.trans_lt hT) q B x N
    hD₀ hL₁ hA (le_max_right _ _) hΓ hs hb k 0 (by simpa using hk) a
  simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
  exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL₁ hk) hA)
end PoincareMT.nD
end
section
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Topology
open Poincare.Geometry.Riemannian.akh
namespace PoincareMT.nD
theorem wU6
    {M : Type*} [Qb M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) {ε : ℝ} {f : e8 → M}
    (hf : Qf ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f
      (univ ×ˢ Ioo (-ε⁻¹) ε⁻¹)) :
    akJ ε (oP g f) := by
  intro q a b x hx
  let c := chartAt (Qa ℝ (Fin 2)) q
  let U : Set e8 := univ ×ˢ Ioo (-ε⁻¹) ε⁻¹
  have hU : IsOpen U := isOpen_univ.prod isOpen_Ioo
  have hxU : (c.symm x.1, x.2) ∈ U := ⟨mem_univ _, hx.2⟩
  let φ : n6 → M := fun p => f (c.symm p.1, p.2)
  have hmap : Qp 𝓘(ℝ, n6) (𝓡 3) ∞ φ x :=
    (hf.contMDiffAt (hU.mem_nhds hxU)).comp x (byl q x)
  have hscalar : Qh ℝ ∞ (fun y => g.aiY φ y
      (oK a) (oK b)) x :=
    ((g.b4O hmap).clm_apply contDiffAt_const).clm_apply
      contDiffAt_const
  have heq : (fun y => vh (oP g f) c y a b)
      =ᶠ[𝓝 x] (fun y => g.aiY φ y
        (oK a) (oK b)) := by
    have iJ := (byl q).continuous.continuousAt.preimage_mem_nhds
      (hU.mem_nhds hxU)
    filter_upwards [iJ] with y hy
    have h := dRk g q f y
      ((hf.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)) a b
    exact h
  exact (hscalar.congr_of_eventuallyEq heq).contDiffWithinAt
end PoincareMT.nD
end
section
open Set Filter
open scoped Manifold ContDiff Topology InnerProductSpace
namespace PoincareMT.nD
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
noncomputable def btS {g : RiemannianMetric 3 cZ}
    (e : ahQ g) (q : aZ)
    (p : n6) : cZ :=
  e.coordinate ((chartAt E₂ q).symm p.1, p.2)
theorem wV1
    (u : ℝ) (q : aZ) (p v w : n6) :
    ewu u p v w =
      cST u ((chartAt E₂ q).symm p.1, p.2)
        (mfderiv (𝓡 2) (𝓡 2) (chartAt E₂ q).symm p.1 v.1, v.2)
        (mfderiv (𝓡 2) (𝓡 2) (chartAt E₂ q).symm p.1 w.1, w.2) := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  simp only [lPd, cST]
  have h := jPZ (E := Qa ℝ (Fin 3)) (n := 2)
    q p.1 v.1 w.1
  rw [h]
  ring
variable {g : RiemannianMetric 3 cZ} (e : ahQ g)
theorem pvd (q : aZ)
    {p : n6} (hp : 0 < p.2) :
    Qp 𝓘(ℝ, n6) (𝓡 3) ∞
      (btS e q) p :=
  (dp6 e (z := ((chartAt E₂ q).symm p.1, p.2)) hp).comp p
    (byl q p)
theorem pvs (q : aZ)
    {p : n6} (hp : 0 < p.2)
    (v : n6) :
    mfderiv 𝓘(ℝ, n6) (𝓡 3) (btS e q) p v =
      mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e.coordinate
        ((chartAt E₂ q).symm p.1, p.2)
        (mfderiv (𝓡 2) (𝓡 2) (chartAt E₂ q).symm p.1 v.1, v.2) := by
  have hf := (dp6 e
      (z := ((chartAt E₂ q).symm p.1, p.2)) hp).mdifferentiableAt (by simp)
  let c := chartAt E₂ q
  have hc : Qu (𝓡 2) (𝓡 2) c.symm p.1 := by
    apply ((contMDiffOn_chart_symm (I := 𝓡 2) (n := ∞) (x := q)).contMDiffAt
      ?_).mdifferentiableAt (by simp)
    exact c.open_target.mem_nhds (by rw [bfL]; trivial)
  let L₁ := ContinuousLinearMap.fst ℝ E₂ ℝ
  let L₂ := ContinuousLinearMap.snd ℝ E₂ ℝ
  have h₁ := hc.comp p L₁.mdifferentiableAt
  have h₂ := L₂.mdifferentiableAt (x := p)
  have hh := mfderiv_comp p hf (h₁.prodMk h₂)
  have hL₁ : mfderiv 𝓘(ℝ, n6) (𝓡 2) Prod.fst p = L₁ :=
    L₁.mfderiv_eq
  have hL₂ : mfderiv 𝓘(ℝ, n6) 𝓘(ℝ, ℝ) L₂ p = L₂ :=
    L₂.mfderiv_eq
  rw [mfderiv_prodMk h₁ h₂, mfderiv_comp p hc L₁.mdifferentiableAt, hL₁, hL₂] at hh
  exact congrArg (fun L => L v) hh
theorem wVf (s : ℝ) (q : aZ)
    {p : n6} (hp : 2 < p.2)
    (v w : n6) :
    bJt e s (btS e q p)
      (mfderiv 𝓘(ℝ, n6) (𝓡 3) (btS e q) p v)
      (mfderiv 𝓘(ℝ, n6) (𝓡 3) (btS e q) p w) =
    ewu s p v w := by
  have hp0 : 0 < p.2 := lt_trans (by norm_num : (0 : ℝ) < 2) hp
  rw [pvs e q hp0 v, pvs e q hp0 w]
  change bJt e s
      (e.coordinate ((chartAt E₂ q).symm p.1, p.2))
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e.coordinate
        ((chartAt E₂ q).symm p.1, p.2)
        (mfderiv (𝓡 2) (𝓡 2) (chartAt E₂ q).symm p.1 v.1, v.2))
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e.coordinate
        ((chartAt E₂ q).symm p.1, p.2)
        (mfderiv (𝓡 2) (𝓡 2) (chartAt E₂ q).symm p.1 w.1, w.2)) = _
  rw [pvn e s hp]
  exact (wV1
    s q p v w).symm
end PoincareMT.nD
end
section
open Set
open scoped Manifold ContDiff
namespace PoincareMT.nD
variable {g : RiemannianMetric 3 cZ}
theorem w0W (e : ahQ g)
    (h : RiemannianMetric 3 cZ) {R : ℝ} (hR : 3 ≤ R) :
    EqOn (dc1 e h R).jd h.jd
      (bjs e (R - 1)) := by
  intro x hx
  apply wUj
  by_cases hc : x ∈ e.carrier
  · have hs := e.inverse_domain x hc
    have ju : (e.inverse x).2 < R - 1 := by
      apply (fVN e (by linarith) hs).mp
      simpa only [e.aZ2 hc] using hx
    change ax0 e x ≤ R
    rw [ax0, if_pos hc]
    have hp := mul_le_mul_of_nonneg_left
      (Real.smoothTransition.le_one ((e.inverse x).2 - 1)) hs
    nlinarith
  · simp only [ax0, if_neg hc]
    linarith
theorem lQF (e : ahQ g)
    (h : RiemannianMetric 3 cZ) {R : ℝ} (hR : 3 ≤ R) :
    EqOn (dc1 e h R).jd g.jd
      (cbX e (R + 2)) := by
  rintro _ ⟨z, hz, rfl⟩
  apply wUk
  rw [fVM e (by linarith [hz.2.1])]
  linarith [hz.2.1]
abbrev dqe (e : ahQ g) {R : ℝ} (hR : 3 ≤ R) :=
  bJv e (by linarith : 1 < R + 2)
noncomputable def fVZ (e : ahQ g)
    (h : RiemannianMetric 3 cZ) {R : ℝ} (hR : 3 ≤ R) :
    RiemannianMetric 3 (dqe e hR) :=
  jQC e (dc1 e h R) (by linarith : 1 < R + 2)
    (lQF e h hR)
noncomputable def jQu (e : ahQ g)
    {R : ℝ} (hR : 3 ≤ R) (i : Bool) : cZ → dqe e hR :=
  dc5 e (by linarith : 1 < R + 2) i
theorem lQG (e : ahQ g) (R : ℝ) :
    bjs e (R - 1) ⊆ bjs e ((R + 2) + 1) :=
  lQw e (by linarith)
theorem w0d (e : ahQ g)
    {R : ℝ} (hR : 3 ≤ R) (i : Bool) :
    Qf (𝓡 3) (𝓡 3) ∞ (jQu e hR i) (bjs e (R - 1)) :=
  (jQy e (by linarith : 1 < R + 2) i).mono
    (lQG e R)
theorem w0e (e : ahQ g)
    {R : ℝ} (hR : 3 ≤ R) (i : Bool) {x : cZ}
    (hx : x ∈ bjs e (R - 1)) :
    (mfderiv (𝓡 3) (𝓡 3) (jQu e hR i) x).IsInvertible :=
  jQx e (by linarith : 1 < R + 2) i
    (lQG e R hx)
theorem w0f (e : ahQ g)
    (h : RiemannianMetric 3 cZ) {R : ℝ} (hR : 3 ≤ R) (i : Bool)
    {x : cZ} (hx : x ∈ bjs e (R - 1)) :
    (fVZ e h hR).c7 (jQu e hR i) x =
      h.jd x := by
  ext u v
  have hp := pw5 e (dc1 e h R)
    (by linarith : 1 < R + 2) (lQF e h hR) i
    (lQG e R hx) u v
  exact hp.symm.trans (congrArg (fun B => B u v)
    (w0W e h hR hx))
theorem wZ8 (e : ahQ g)
    (h : RiemannianMetric 3 cZ) {R : ℝ} (hR : 3 ≤ R)
    (D : aO (dc1 e h R)) (m : ℕ) {C : ℝ}
    (hbound : ∀ x : cZ, D.aah m x ≤ C)
    (D' : aO (fVZ e h hR)) (q : dqe e hR) :
    D'.aah m q ≤ C :=
  w0X e (dc1 e h R) D
    (by linarith : 1 < R + 2) (lQF e h hR)
    m hbound D' q
theorem w0g (e : ahQ g)
    {K : Set cZ} (hK : Qi K) :
    ∀ᶠ k : ℕ in Filter.atTop, K ⊆ bjs e ((k : ℝ) + 4) := by
  obtain ⟨R, _hR, hKR⟩ := pwY e hK
  obtain ⟨N, hN⟩ := exists_nat_gt R
  filter_upwards [Filter.eventually_ge_atTop N] with k hk
  apply hKR.trans (lQw e ?_)
  have hNk : (N : ℝ) ≤ k := by exact_mod_cast hk
  linarith
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.nJ
variable {M X : Type u} [Qb M] [Qb X]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qd (Qa ℝ (Fin 3)) X]
  [Qe (𝓡 3) ∞ M] [Qe (𝓡 3) ∞ X]
  [Qk M] [Qk X] [Qq M] [Qq X]
  [T3Space M] [T3Space X]
  {g : RiemannianMetric 3 M} {h : RiemannianMetric 3 X}
theorem wTs (N : nJ g)
    (f : Diffeomorph (𝓡 3) (𝓡 3) M X ∞) (hf : ame g h f 1)
    (D : aO h) (bAV bP0 : d9 h)
    (lOB : bAV.epsilon = N.epsilon)
    (lOC : bP0.epsilon = N.epsilon)
    (lOD : bAV.connection = D)
    (lOE : bP0.connection = D)
    (fVG : bAV.carrier = f '' N.j9.carrier)
    (lOF : bP0.carrier = f '' N.tZ.carrier)
    (lOG : bP0.lK = f '' N.aa4)
    (lOH : bAV.region (-N.epsilon⁻¹) (-N.epsilon⁻¹ / 2) =
      f '' N.j9.region (-N.epsilon⁻¹) (-N.epsilon⁻¹ / 2)) :
    ∃ H : nJ h, H.epsilon = N.epsilon ∧ H.aan = N.aan ∧
      H.connection = D ∧ H.core = f '' N.core ∧ H.carrier = f '' N.carrier := by
  classical
  let : T25Space X := T3Space.t25Space
  let : T2Space X := T25Space.t2Space
  have hscalar := nD.gFq f hf N.connection D
  have hsup := nD.ptE f hf N.connection D
  have hball := nD.wTt g h f hf
  have z9 := nD.wTu g h f hf
  have puz (U : Set M) : f '' closure U = closure (f '' U) :=
    f.toHomeomorph.image_closure U
  have puA (U : Set M) : f '' frontier U = frontier (f '' U) :=
    f.toHomeomorph.image_frontier U
  have hclosure (x : M) (r : ℝ) :
      closure (h.ball (f x) r) = f '' closure (g.ball x r) := by
    rw [← hball, puz]
  obtain ⟨model⟩ := N.wTd f
  let H : nJ h := {
    epsilon := N.epsilon
    epsilon_pos := N.epsilon_pos
    aBZ := N.aBZ
    aan := N.aan
    axN := N.axN
    carrier := f '' N.carrier
    rO := f.toHomeomorph.isOpenMap _ N.rO
    vQ := f '' N.vQ
    aCB := N.aCB.image f.continuous
    core := f '' N.core
    aA1 := N.aA1.image f
    ar6 := by
      rw [N.ar6]
      exact f.toHomeomorph.image_interior _
    puncture := N.puncture
    aqJ := N.aqJ
    aIN := model
    connection := D
    j9 := bAV
    afa := lOB
    aoh := by rw [fVG]; exact image_mono N.aoh
    baK := lOD
    al8 := by
      rw [fVG, N.al8]
      exact Set.image_sdiff f.injective _ _
    aa4 := f '' N.aa4
    tZ := bP0
    aA0 := lOC
    aEz := by rw [lOF]; exact image_mono N.aEz
    bq1 := lOE
    ar5 := lOG.symm
    a87 := by
      rw [fVG, N.a87, ← puA]
      exact Set.image_inter f.injective
    aUy := by
      rw [lOH, ← puz]
      exact image_mono N.aUy
    aoY := image_mono N.aoY
    aFw := by
      rw [← puA, N.aFw]
    bdR := N.wTe f
    ahx := by
      rintro _ ⟨x, hx, rfl⟩
      rw [hscalar]
      exact N.ahx x hx
    aPT := by
      rw [nD.puB g h f hf, hsup]
      exact N.aPT
    aKj := by
      obtain ⟨b, hb, hratio⟩ := N.aKj
      refine ⟨b, hb, ?_⟩
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      rw [hscalar, hscalar]
      exact hratio x hx y hy
    aUB := by
      rw [z9, hsup]
      exact N.aUB
    ajj := N.ajj ∘ f.symm
    aOC := by
      rintro _ ⟨y, hy, rfl⟩
      simpa only [Function.comp_apply, f.symm_apply_apply] using N.aOC y hy
    a28 := by
      rintro _ ⟨y, hy, rfl⟩
      simp only [Function.comp_apply, f.symm_apply_apply]
      rw [← hball, hsup]
      exact N.a28 y hy
    aZP := by
      rintro _ ⟨y, hy, rfl⟩
      simp only [Function.comp_apply, f.symm_apply_apply]
      rw [hclosure]
      exact image_mono (N.aZP y hy)
    boL := by
      rintro _ ⟨y, hy, rfl⟩
      simp only [Function.comp_apply, f.symm_apply_apply]
      rw [hclosure]
      exact (N.boL y hy).image f.continuous
    bkV := by
      obtain ⟨b, hb, hbound⟩ := N.bkV
      refine ⟨b, hb, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      simp only [Function.comp_apply, f.symm_apply_apply]
      rw [← hball, z9]
      exact hbound y hy
    aND := by
      obtain ⟨b, hb, hbound⟩ := N.aND
      refine ⟨b, hb, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      rw [nD.psp f hf N.connection D, hscalar]
      exact hbound x hx
    aUC := by
      obtain ⟨b, hb, hbound⟩ := N.aUC
      refine ⟨b, hb, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      rw [nD.psq f hf N.connection D, hscalar]
      exact hbound x hx
  }
  exact ⟨H, rfl, rfl, rfl, rfl, rfl⟩
end PoincareMT.nJ
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
namespace PoincareMT.d9
variable {M X : Type*} [Qb M] [Qb X]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qd (Qa ℝ (Fin 3)) X]
  [Qe (𝓡 3) ∞ M] [Qe (𝓡 3) ∞ X] [T2Space X]
  {g : RiemannianMetric 3 M} {h : RiemannianMetric 3 X}
theorem puK (N : d9 g)
    (f : Diffeomorph (𝓡 3) (𝓡 3) M X ∞) (hf : ame g h f 1)
    (D : aO h) :
    ∃ E : d9 h, E.epsilon = N.epsilon ∧ E.scale = N.scale ∧
      E.center = f N.center ∧ E.connection = D ∧ E.carrier = f '' N.carrier ∧
      E.lK = f '' N.lK ∧
      ∀ a b : ℝ, -N.epsilon⁻¹ ≤ a → b ≤ N.epsilon⁻¹ →
        E.region a b = f '' N.region a b := by
  have hc : N.center ∈ N.cO '' (univ ×ˢ ({0} : Set ℝ)) := by
    rw [← N.amF]
    exact N.aay
  obtain ⟨⟨q, s⟩, ⟨_, hs⟩, hcenter⟩ := hc
  have hs0 : s = 0 := hs
  subst s
  let e := f.toHomeomorph.toOpenPartialHomeomorph
  have he : (e : M → X) = f := rfl
  have hdom : Ioo (-N.epsilon⁻¹ + (0 : ℝ)) (N.epsilon⁻¹ + 0) ⊆
      Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by simp only [add_zero, Subset.rfl]
  have hsource : N.region (-N.epsilon⁻¹ + (0 : ℝ)) (N.epsilon⁻¹ + 0) ⊆
      e.source := subset_univ _
  have hscalar : 0 < D.aF (e (N.cO (q, 0))) := by
    change 0 < D.aF (f (N.cO (q, 0)))
    rw [nD.gFq f hf N.connection D, hcenter]
    exact N.aiy
  have jg : N.scale = D.aF (e (N.cO (q, 0))) ^
      (-1 / 2 : ℝ) := by
    change N.scale = D.aF (f (N.cO (q, 0))) ^ (-1 / 2 : ℝ)
    rw [nD.gFq f hf N.connection D, hcenter]
    exact N.aye
  have lZ : acF N.epsilon 0 (fun z v w => N.scale⁻¹ ^ 2 *
      oP h (fun z => e (N.cO (z.1, z.2 + 0))) z v w) := by
    simpa only [he, add_zero, Prod.mk.eta, Function.comp_def] using
      N.wSY f hf
  let E := N.flX e f.contMDiff.contMDiffOn f.symm.contMDiff.contMDiffOn
    N.epsilon_pos N.aiJ hdom hsource D q N.iO hscalar jg lZ
  have aKF := N.jPR e f.contMDiff.contMDiffOn
    f.symm.contMDiff.contMDiffOn N.epsilon_pos N.aiJ hdom hsource
    D q N.iO hscalar jg lZ rfl rfl
  refine ⟨E, rfl, rfl, ?_, rfl, aKF.1, aKF.2, ?_⟩
  · exact congrArg f hcenter
  · intro a b ha hb
    simpa only [he, add_zero] using N.jPJ e f.contMDiff.contMDiffOn
      f.symm.contMDiff.contMDiffOn N.epsilon_pos N.aiJ hdom hsource
      D q N.iO hscalar jg lZ a b ha hb
end PoincareMT.d9
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.nJ
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qk M] [Qq M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M} (N : nJ g) (Q : ℝ) (hQ : 0 < Q)
omit [T2Space M] in
private theorem puL : N.carrier.Nonempty :=
  ⟨N.j9.center, N.aoh
    (N.j9.abQ N.j9.aay)⟩
theorem wTB :
    aog (M13.ado g Q hQ) N.carrier <
      ENNReal.ofReal (N.aan * aem
        (M13.ado g Q hQ) (M13.aol N.connection Q hQ)
        N.carrier ^ (-1 / 2 : ℝ)) := by
  have hne := N.puL
  have hs := N.lOb subset_rfl hne
  rw [M13.lOr,
    M13.ptP N.connection Q hQ N.carrier hs.le,
    show -(-1 / 2 : ℝ) = 1 / 2 by ring, ← Real.sqrt_eq_rpow,
    mul_left_comm N.aan, ENNReal.ofReal_mul (Real.sqrt_nonneg Q)]
  exact (ENNReal.mul_right_strictMono
    (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr hQ)).ne' ENNReal.ofReal_ne_top)
    N.aPT
theorem wTC :
    m7 (M13.ado g Q hQ) N.carrier <
      ENNReal.ofReal N.aan * ENNReal.ofReal (aem
        (M13.ado g Q hQ) (M13.aol N.connection Q hQ)
        N.carrier ^ (-3 / 2 : ℝ)) := by
  have hne := N.puL
  have hs := N.lOb subset_rfl hne
  rw [M13.lOp,
    M13.ptP N.connection Q hQ N.carrier hs.le,
    show -(-3 / 2 : ℝ) = 3 / 2 by ring,
    ENNReal.ofReal_mul (Real.rpow_nonneg hQ.le _), mul_left_comm]
  exact (ENNReal.mul_right_strictMono
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hQ _)).ne' ENNReal.ofReal_ne_top)
    N.aUB
theorem wTD {y : M} (hy : y ∈ N.core) :
    aem (M13.ado g Q hQ)
      (M13.aol N.connection Q hQ)
      (RiemannianMetric.ball (M13.ado g Q hQ) y
        (Real.sqrt Q * N.ajj y)) =
      (Real.sqrt Q * N.ajj y)⁻¹ ^ 2 := by
  rw [M13.flW,
    M13.lOa N.connection Q hQ,
    N.a28 y hy]
  simp only [mul_inv_rev, mul_pow, inv_pow, Real.sq_sqrt hQ.le, div_eq_mul_inv]
omit [T2Space M] in
theorem wTE :
    ∃ bound : ℝ, N.aan⁻¹ < bound ∧ ∀ y ∈ N.core,
      ENNReal.ofReal (bound * (Real.sqrt Q * N.ajj y) ^ 3) ≤
        m7 (M13.ado g Q hQ)
          (RiemannianMetric.ball (M13.ado g Q hQ) y
            (Real.sqrt Q * N.ajj y)) := by
  obtain ⟨b, hb, z9⟩ := N.bkV
  refine ⟨b, hb, ?_⟩
  intro y hy
  have hpow : Q ^ (3 / 2 : ℝ) = (Real.sqrt Q) ^ 3 := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hQ,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
    calc
      Q * Real.sqrt Q = (Real.sqrt Q) ^ 2 * Real.sqrt Q := by rw [Real.sq_sqrt hQ.le]
      _ = _ := by ring
  rw [M13.flW, M13.lOp]
  simp only [Real.rpow_eq_pow, Nat.cast_ofNat]
  rw [hpow, mul_pow,
    mul_left_comm b, ENNReal.ofReal_mul (pow_nonneg (Real.sqrt_nonneg Q) 3)]
  exact mul_le_mul_right (z9 y hy) _
theorem wTF :
    ∃ bound : ℝ, bound < N.aan ∧ ∀ x ∈ N.carrier,
      aje (M13.ado g Q hQ)
        (M13.aol N.connection Q hQ) x ≤
          bound * (M13.aol N.connection Q hQ).aF x ^
            (3 / 2 : ℝ) := by
  obtain ⟨b, hb, awQ⟩ := N.aND
  refine ⟨b, hb, ?_⟩
  intro x hx
  rw [M13.lNe, M13.dEp,
    Real.div_rpow (N.ahx x hx).le hQ.le]
  calc
    _ ≤ (b * N.connection.aF x ^ (3 / 2 : ℝ)) / Q ^ (3 / 2 : ℝ) :=
      div_le_div_of_nonneg_right (awQ x hx) (Real.rpow_pos_of_pos hQ _).le
    _ = _ := by ring
theorem wTG :
    ∃ bound : ℝ, bound < N.aan ∧ ∀ x ∈ N.carrier,
      |(M13.aol N.connection Q hQ).laplacian
          (M13.aol N.connection Q hQ).aF x +
        2 * (M13.aol N.connection Q hQ).z6 x| ≤
          bound * (M13.aol N.connection Q hQ).aF x ^ 2 := by
  obtain ⟨b, hb, ay2⟩ := N.aUC
  refine ⟨b, hb, ?_⟩
  intro x hx
  rw [M13.lNf, M13.dEp,
    abs_div, abs_of_pos (sq_pos_of_pos hQ), div_pow]
  calc
    _ ≤ (b * N.connection.aF x ^ 2) / Q ^ 2 :=
      div_le_div_of_nonneg_right (ay2 x hx) (sq_nonneg Q)
    _ = _ := by ring
end PoincareMT.nJ
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.nJ
variable {M X : Type*} [Qb M] [Qb X]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qk M] [Qq M] [T3Space M]
  {m : ℕ} [Qd (Qa ℝ (Fin m)) X] [Qe (𝓡 m) ∞ X]
  [T3Space X] [ConnectedSpace X] {g : RiemannianMetric 3 M} (N : nJ g)
theorem wS8
    (h : RiemannianMetric m X) (hcomplete : mC h)
    (e : OpenPartialHomeomorph M X)
    (hf : Qf (𝓡 3) (𝓡 m) 1 e e.source)
    (hi : Qf (𝓡 m) (𝓡 3) 1 e.symm e.target)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (cQ : epsilon ≤ 1 / 8)
    (aHs : N.epsilon < epsilon)
    (w7 : closure (N.awn (2 / epsilon - N.epsilon⁻¹)) ⊆ e.source)
    (hbound : ∀ x ∈ closure (N.awn (2 / epsilon - N.epsilon⁻¹)),
      ∀ v : Qc (𝓡 3) x,
      g.cV x v ≤ 2 * h.cV (e x) (mfderiv (𝓡 3) (𝓡 m) e x v))
    {R : X → ℝ} (hR : Qt R)
    (fq : ∀ x ∈ N.aa4, (2 * N.j9.scale ^ 2)⁻¹ ≤ R (e x))
    {o : M} (ho : o ∈ N.vQ) (hRo : 0 < R (e o)) :
    ∃ r : ℝ, 0 < r ∧ r ≤ (Real.sqrt (R (e o)))⁻¹ ∧
      sSup (R '' h.ball (e o) r) = r⁻¹ ^ 2 ∧
      Qi (closure (h.ball (e o) r)) ∧
      closure (h.ball (e o) r) ⊆ e '' N.awn (2 / epsilon - N.epsilon⁻¹) := by
  let c := 1 / (4 * epsilon) - N.epsilon⁻¹
  let d := 1 / (2 * epsilon) - N.epsilon⁻¹
  let b := 2 / epsilon - N.epsilon⁻¹
  let L := N.j9.scale / (4 * epsilon)
  have he := hepsilon.ne'
  have hs := N.j9.iO.ne'
  have aiw : 0 < 1 / (4 * epsilon) := by positivity
  have htwo : 1 / (2 * epsilon) = 2 * (1 / (4 * epsilon)) := by ring
  have hone : 1 / epsilon = 4 * (1 / (4 * epsilon)) := by ring
  have height : 2 / epsilon = 8 * (1 / (4 * epsilon)) := by ring
  have hc : -N.epsilon⁻¹ < c := by dsimp [c]; linarith
  have hcd : c < d := by dsimp [c, d]; linarith
  have hdb : d < b := by dsimp [d, b]; linarith
  have fVE : epsilon⁻¹ < N.epsilon⁻¹ :=
    (inv_lt_inv₀ hepsilon N.epsilon_pos).mpr aHs
  have hb : b < N.epsilon⁻¹ := by
    dsimp [b]
    rw [div_eq_mul_inv]
    linarith
  have hL : 0 < L := div_pos N.j9.iO (by positivity)
  have hmu : 0 < (2 * N.j9.scale ^ 2)⁻¹ := by positivity
  have o8 : 1 < (2 * N.j9.scale ^ 2)⁻¹ * L ^ 2 := by
    have hid : (2 * N.j9.scale ^ 2)⁻¹ * L ^ 2 = 1 / (32 * epsilon ^ 2) := by
      dsimp [L]
      field_simp
      ring
    rw [hid]
    apply (lt_div_iff₀ (by positivity : 0 < 32 * epsilon ^ 2)).mpr
    have hsq := (sq_le_sq₀ hepsilon.le (by norm_num : (0 : ℝ) ≤ 1 / 8)).mpr cQ
    nlinarith
  have uj : (2 / N.j9.scale) * 2 * L ≤ b - d := by
    have hid : (2 / N.j9.scale) * 2 * L = 1 / epsilon := by
      dsimp [L]
      field_simp
      ring
    rw [hid]
    dsimp [b, d]
    linarith
  exact N.wS9 h hcomplete e hf hi hc hcd hdb hb
    (by norm_num : (0 : ℝ) < 2) w7 hbound hmu hL o8 uj hR fq ho hRo
end PoincareMT.nJ
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff
namespace PoincareMT.nD
theorem wRB {n : ℕ} {M : Type*} [Qb M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    {J : Set ℝ} (F : bY n M J) {a b K : ℝ} (hab : a < b)
    (hJ : Icc a b ⊆ J) (U : Set M)
    (hbound : ∀ s ∈ Ioc a b, ∀ q ∈ U, |(F.connection s).iQ q| ≤ K) :
    ∀ s ∈ Icc a b, ∀ q ∈ U, (F.connection s).iQ q ≤ K := by
  intro s hs q hq
  have hc : Qn (fun t => (F.connection t).iQ q) (Icc a b) := by
    have h := (F.ptO 0).comp
      (continuousOn_id.prodMk continuousOn_const)
      (fun t ht => ⟨hJ ht, mem_univ q⟩)
    simpa only [Function.comp_def, id_eq, aO.aXU] using h
  have hclosure : closure (Ioc a b) = Icc a b := closure_Ioc (ne_of_lt hab)
  apply le_on_closure (fun t ht => (le_abs_self _).trans (hbound t ht q hq))
    (by rwa [hclosure]) continuousOn_const
  rwa [hclosure]
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle
namespace PoincareMT.aO
theorem prS
    {M : Type*} [Qb M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} (D : aO g) (x : M)
    (hsec : ∀ v w : Qc (𝓡 3) x, 0 ≤ D.jW x v w v w) :
    D.iQ x ≤ D.aF x := by
  obtain ⟨k1, k2, k3, h12, h23, asM, hscalar, hnorm⟩ :=
    D.eHK D.dPh x
  have hk3 : 0 ≤ k3 := by
    rw [← asM]
    apply Real.sInf_nonneg
    rintro z ⟨v, w, _, rfl⟩
    exact hsec v w
  have hk2 : 0 ≤ k2 := hk3.trans h23
  have hk1 : 0 ≤ k1 := hk2.trans h12
  have hR : 0 ≤ D.aF x := by rw [hscalar]; positivity
  have hsq : D.iQ x ^ 2 ≤ D.aF x ^ 2 := by
    rw [hnorm, hscalar]
    nlinarith [mul_nonneg hk1 hk2, mul_nonneg hk1 hk3, mul_nonneg hk2 hk3]
  nlinarith [sq_nonneg (D.iQ x - D.aF x)]
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff
namespace PoincareMT.nD
open M04
theorem wRD
    {J : Set ℝ} {a b : ℝ} (hab : a < b)
    (F : bY 3 (Qa ℝ (Fin 3)) J) (hJ : Icc a b ⊆ J)
    {K : Set (Qa ℝ (Fin 3))} (hK : Qi K)
    {q : Qa ℝ (Fin 3) → ℝ} (hq : Qo (𝓡 3) 𝓘(ℝ, ℝ) ∞ q)
    {speed : ℝ}
    (aFj : ∀ t ∈ Icc a b, ∀ x ∈ K,
      q x + speed * (t - a) = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) q x ≠ 0)
    (hnonneg : ∀ t ∈ Icc a b, (F.connection t).ahW)
    (fq : ∀ t ∈ Icc a b, ∀ x ∈ K \ interior K,
      q x + speed * (t - a) ≤ 0) :
    ∃ A : ℝ, 0 < A ∧ ∀ epsilon : ℝ, 0 ≤ epsilon →
      (∀ x ∈ K, epsilon * expNegInvGlue (q x) ≤ cuQ (F.connection a) x) →
      ∀ t ∈ Icc a b, ∀ x ∈ K,
        epsilon * Real.exp (-A * (t - a)) * expNegInvGlue (q x + speed * (t - a)) ≤
          cuQ (F.connection t) x := by
  obtain ⟨A, hA, hbar⟩ := ljH F hJ isOpen_univ
    hq.contMDiffOn hK (subset_univ K) aFj
  refine ⟨A, hA, fun epsilon hepsilon oC => ?_⟩
  let B := fun t x => epsilon * Real.exp (-A * (t - a)) *
    expNegInvGlue (q x + speed * (t - a))
  let V := fun t x => epsilon * Real.exp (-A * (t - a)) *
    (-A * expNegInvGlue (q x + speed * (t - a)) +
      speed * deriv expNegInvGlue (q x + speed * (t - a)))
  have hqC : Qn (fun z : ℝ × Qa ℝ (Fin 3) => q z.2)
      (Icc a b ×ˢ K) := (hq.continuous.comp continuous_snd).continuousOn
  have hBC : Qn (Function.uncurry B) (Icc a b ×ˢ K) :=
    (continuousOn_const.mul
      ((continuous_const.mul (continuous_fst.sub continuous_const)).rexp.continuousOn)).mul
      ((expNegInvGlue.contDiff (n := (⊤ : ℕ∞))).continuous.comp_continuousOn
        (hqC.add (continuous_const.mul (continuous_fst.sub continuous_const)).continuousOn))
  have hBs (t : ℝ) : Qo (𝓡 3) 𝓘(ℝ, ℝ) ∞ (B t) :=
    contMDiff_const.mul
      (expNegInvGlue.contDiff.contMDiff.comp (hq.add contMDiff_const))
  have hBd (t : ℝ) (x : Qa ℝ (Fin 3)) :
      Ql (fun s => B s x) (V t x) t := by
    have h := (ljz q A speed epsilon (t - a) x).comp t
      ((hasDerivAt_id t).sub_const a)
    simpa only [Function.comp_def, id_eq, mul_one] using h
  have aq1 (t : ℝ) (ht : t ∈ Icc a b) (x : Qa ℝ (Fin 3))
      (hx : x ∈ K \ interior K) : B t x ≤ 0 := by
    simp only [B, expNegInvGlue.zero_of_nonpos (fq t ht x hx), mul_zero, le_refl]
  have hi (x : Qa ℝ (Fin 3)) (hx : x ∈ K)
      (p : Qa ℝ (Fin 3) × Qa ℝ (Fin 3))
      (hp : p ∈ a7S 3) :
      B a x ≤ (F.connection a).jW x p.1 p.2 p.1 p.2 /
        aj1 (F.metric a) x p.1 p.2 := by
    simpa only [B, sub_self, mul_zero, Real.exp_zero, mul_one, add_zero] using
      (oC x hx).trans (prH (F.connection a) x p hp)
  have hcomp := wRq hab F hJ hK B V hBC
    (fun t _ => hBs t) (fun t _ x _ => (hBd t x).hasDerivWithinAt)
    (fun t ht x hx => hbar epsilon hepsilon t ⟨ht.1.le, ht.2⟩ x (interior_subset hx))
    aq1 hnonneg hi
  exact fun t ht x hx => lMP (F.connection t) x (hcomp t ht x hx)
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency true
set_option autoImplicit true
namespace PoincareMT.M04
export PoincareMT.aaH (idq)
end PoincareMT.M04
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff
namespace PoincareMT.nD
theorem w1S (g₀ : k5) {r : ℝ} (hr : 0 ≤ r) :
    0 < g₀.connection.jW (EuclideanSpace.single (0 : Fin 3) r)
      (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := by
  obtain ⟨δ, hδ, htip⟩ := w1T g₀
  by_cases cQ : r < δ
  · exact htip r hr cQ
  have hrpos : 0 < r := hδ.trans_le (le_of_not_gt cQ)
  have hh : 0 < δ / 2 := half_pos hδ
  have kF := htip (δ / 2) hh.le (half_lt_self hδ)
  rw [pxm g₀ hh] at kF
  have gsW : bMB g₀ (δ / 2) ^ 2 < 1 := by
    have hm := (div_pos_iff_of_pos_right (sq_pos_of_pos hh)).mp kF
    have hp := (mul_pos_iff_of_pos_left (dc9 g₀ (δ / 2)).2).mp hm
    linarith
  have w1U : bMB g₀ (δ / 2) < 1 := by nlinarith
  have hle := pxn g₀ hh hrpos
    ((half_le_self hδ.le).trans (le_of_not_gt cQ))
  have hq : bMB g₀ r < 1 := hle.trans_lt w1U
  have hn := w1V g₀ hrpos
  have hp : 0 < 1 - bMB g₀ r ^ 2 := by
    have hm : 0 < (1 - bMB g₀ r) * (1 + bMB g₀ r) :=
      mul_pos (sub_pos.mpr hq) (by linarith)
    nlinarith
  rw [pxm g₀ hrpos]
  exact div_pos (mul_pos (dc9 g₀ r).2 hp) (sq_pos_of_pos hrpos)
theorem w1W (g₀ : k5)
    {r : ℝ} (hr : 0 ≤ r) :
    0 < g₀.connection.aF (EuclideanSpace.single (0 : Fin 3) r) := by
  let x : cZ := EuclideanSpace.single 0 r
  have hn := M04.ffU g₀.connection x
    (g₀.bk5 x)
  have hp := w1S g₀ hr
  by_contra h
  have hs : g₀.connection.aF x = 0 := le_antisymm (le_of_not_gt h) hn
  have hz := M04.ljq
    g₀.connection x (g₀.bk5 x) hs
    (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
    (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
    (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
    (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
  change g₀.connection.jW (EuclideanSpace.single (0 : Fin 3) r) _ _ _ _ = 0 at hz
  rw [hz] at hp
  exact (lt_irrefl 0) hp
theorem w1X (g₀ : k5)
    (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (x : cZ) :
    g₀.connection.aF (aav A x) = g₀.connection.aF x := by
  have hf : Qo (𝓡 3) (𝓡 3) ∞ (aav A) :=
    contMDiff_iff_contDiff.mpr (eT7 A).toContinuousLinearMap.contDiff
  exact (g₀.connection.av9 g₀.connection isOpen_univ
    hf.contMDiffOn (fun y _ u v => (g₀.apb A y u v).symm) (mem_univ x)).symm
theorem w1Y (g₀ : k5) (x : cZ) :
    0 < g₀.connection.aF x := by
  obtain ⟨A, hA⟩ := lOj x
  rw [← hA, w1X]
  exact w1W g₀ (norm_nonneg x)
theorem jO0 (g₀ : k5) :
    Nonempty (aHV g₀) :=
  w1Z g₀ (w1Y g₀)
end PoincareMT.nD
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.nD
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [T3Space M] [Qk M] [Qq M] [SecondCountableTopology M]
  {I : mO} {F : bY 3 M I.domain}
  (R : asF F.metric I)
local notation "G" => aza (I := I) (F := F) R
theorem wO1
    {C : l5.{u}} {origin scale : ℝ} {K : Set ℝ} {U : Set C.carrier}
    (e : abI (G) C origin scale K U) (hU : IsOpen U)
    (s : ℝ) (hs : s ∈ K)
    (ht : origin + s / scale ∈ I.domain) {x : C.carrier} (hx : x ∈ U)
    (v w : TangentSpace (𝓡 3) x) :
    let a := iru R e hU s hs ht
    e.abL s hs x v w =
      (M13.ado (F.metric (origin + s / scale)) scale e.iO).inner
        (a x) (mfderiv (𝓡 3) (𝓡 3) a x v) (mfderiv (𝓡 3) (𝓡 3) a x w) := by
  let f := R.product.ag2 ⟨origin + s / scale, ht⟩
  let a := iru R e hU s hs ht
  have he : e.forward s hs = f ∘ a := by
    funext y
    exact (f.apply_symm_apply (e.forward s hs y)).symm
  have ha : MDifferentiableAt (𝓡 3) (𝓡 3) a x :=
    (((psn R e hU s hs ht).1 x hx).contMDiffAt
      (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hd : mfderiv (𝓡 3) (𝓡 3) (e.forward s hs) x =
      (mfderiv (𝓡 3) (𝓡 3) f (a x)).comp (mfderiv (𝓡 3) (𝓡 3) a x) := by
    rw [he]
    exact mfderiv_comp x (f.mdifferentiable (by simp) _) ha
  dsimp only
  unfold abI.abL
  rw [hd, congrFun he x, M13.bHZ]
  exact congrArg (fun b : ℝ => scale * b)
    (R.product.dBx ⟨origin + s / scale, ht⟩ (a x)
      (mfderiv (𝓡 3) (𝓡 3) a x v) (mfderiv (𝓡 3) (𝓡 3) a x w))
theorem wO2 (p : (G).point) {Q : ℝ} (hQ : 0 < Q) :
    let g := M13.ado (F.metric p.1) Q hQ
    let D := M13.aol (F.connection p.1) Q hQ
    let x := bwa R p
    (D.aF x, aje g D x,
      D.laplacian D.aF x + 2 * D.z6 x) =
    ((G).scalar p / Q,
      aje ((G).metric p.1) ((G).connection p.1) p.2 / Q ^ (3 / 2 : ℝ),
      (((G).connection p.1).laplacian ((G).connection p.1).aF p.2 +
        2 * ((G).connection p.1).z6 p.2) / Q ^ 2) := by
  let : T25Space M := T3Space.t25Space
  let : T2Space M := T25Space.t2Space
  let t : I.domain := ⟨p.1, bPX R p⟩
  let f := R.product.ag2 t
  have hf : ame (F.metric p.1) ((G).metric p.1) f 1 := by
    exact irh R.product t
  have hbase : f (bwa R p) = p.2 :=
    ebq R t p.2
  have hs := gFq f hf (F.connection p.1) ((G).connection p.1)
    (bwa R p)
  have hg := psp f hf (F.connection p.1) ((G).connection p.1)
    (bwa R p)
  have he := psq f hf (F.connection p.1) ((G).connection p.1)
    (bwa R p)
  rw [hbase] at hs hg he
  dsimp only
  rw [M13.dEp, M13.lNe,
    M13.lNf, ← hs, ← hg, ← he]
  rfl
theorem wO3 {n : ℕ} {X : Type*} [Qb X]
    [Qd (Qa ℝ (Fin n)) X] [Qe (𝓡 n) ∞ X] [T3Space X]
    (g : RiemannianMetric n X)
    {Q : ℝ} (hQ : 0 < Q) (hcomplete : mC g) :
    mC (M13.ado g Q hQ) :=
  (M13.jkO g (M13.ado g Q hQ)
    (Diffeomorph.refl (𝓡 n) X ∞) Q hQ (M13.aNS g Q hQ)).mpr hcomplete
end PoincareMT.nD
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nD
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
theorem jPd
    {M : Type*} [Qb M] [Qd E₃ M]
    [Qe (𝓡 3) ∞ M] (q : aZ)
    (f : e8 → M) (p : n6)
    (hf : Qu ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) f
      ((chartAt E₂ q).symm p.1, p.2)) (v : n6) :
    mfderiv 𝓘(ℝ, n6) (𝓡 3)
      (fun y => f ((chartAt E₂ q).symm y.1, y.2)) p v =
      mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) f
        ((chartAt E₂ q).symm p.1, p.2)
        (mfderiv (𝓡 2) (𝓡 2) (chartAt E₂ q).symm p.1 v.1, v.2) := by
  let c := chartAt E₂ q
  have hc : Qu (𝓡 2) (𝓡 2) c.symm p.1 := by
    apply ((contMDiffOn_chart_symm (I := 𝓡 2) (n := ∞) (x := q)).contMDiffAt
      ?_).mdifferentiableAt (by simp)
    exact c.open_target.mem_nhds (by rw [bfL]; trivial)
  let A := ContinuousLinearMap.fst ℝ E₂ ℝ
  let B := ContinuousLinearMap.snd ℝ E₂ ℝ
  have ha := hc.comp p A.mdifferentiableAt
  have hb := B.mdifferentiableAt (x := p)
  have h := mfderiv_comp p hf (ha.prodMk hb)
  have hA : mfderiv 𝓘(ℝ, n6) (𝓡 2) Prod.fst p = A :=
    A.mfderiv_eq
  have hB : mfderiv 𝓘(ℝ, n6) 𝓘(ℝ, ℝ) B p = B :=
    B.mfderiv_eq
  rw [mfderiv_prodMk ha hb, mfderiv_comp p hc A.mdifferentiableAt, hA, hB] at h
  exact congrArg (fun L => L v) h
variable {J : Set ℝ} {L : akC.{u} J}
private local instance : Qb L.carrier.carrier := L.carrier.topologicalSpace
private local instance : Qd E₃ L.carrier.carrier := L.carrier.chartedSpace
private local instance : Qe (𝓡 3) ∞ L.carrier.carrier := L.carrier.isManifold
theorem wPN
    {G : uO.{u}} {origin scale : ℝ} {K : Set ℝ}
    {U : Set L.rS.carrier}
    (e : abI G L.rS origin scale K U)
    (coordinate : e8 → L.rS.carrier)
    (q : aZ) (a : L.rS.carrier) {s : ℝ} (hs : s ∈ K)
    (p : n6)
    (hf : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) coordinate
      ((chartAt E₂ q).symm p.1, p.2))
    (ha : coordinate ((chartAt E₂ q).symm p.1, p.2) ∈ (extChartAt (𝓡 3) a).source)
    (i j : Fin 3) :
    let φ := fun y : n6 => coordinate ((chartAt E₂ q).symm y.1, y.2)
    let f := (extChartAt (𝓡 3) a) ∘ φ
    vh (avJ e coordinate s)
        (chartAt E₂ q) p i j -
      vh (oP (L.flow.metric s) coordinate)
        (chartAt E₂ q) p i j =
      ((bJp e a s (f p) - bJq L a s (f p)).bilinearComp
        (fderiv ℝ f p) (fderiv ℝ f p))
        (oK i) (oK j) := by
  dsimp only
  have hφ := hf.comp p ((byl q p).mdifferentiableAt (by simp))
  have hb := jO4 e a hs hφ ha
    (oK i) (oK j)
  have hl := jO5 a s hφ ha
    (oK i) (oK j)
  simp only [ContinuousLinearMap.bilinearComp_apply, sub_apply] at hb hl ⊢
  have hv := jPd q coordinate p hf (oK i)
  have hw := jPd q coordinate p hf (oK j)
  refine ((congrArg₂ (fun v w : ℝ => v - w) hb hl).trans ?_).symm
  simp only [avJ, dif_pos hs, vh,
    oP]
  exact congrArg₂ (fun v w : ℝ => v - w)
    (congrArg₂ (fun V W : E₃ => e.abL s hs
      (coordinate ((chartAt E₂ q).symm p.1, p.2)) V W) hv hw)
    (congrArg₂ (fun V W : E₃ => (L.flow.metric s).inner
      (coordinate ((chartAt E₂ q).symm p.1, p.2)) V W) hv hw)
end PoincareMT.nD
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nD
theorem pr3
    {G : uO.{u}} {C : l5.{u}}
    {origin scale : ℝ} {K : Set ℝ} {U : Set C.carrier}
    (e : abI G C origin scale K U) (hU : IsOpen U)
    {epsilon : ℝ} {coordinate : e8 → C.carrier}
    (apV : Qf ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ coordinate
      (univ ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹))
    (w7 : MapsTo coordinate (univ ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹) U)
    {s : ℝ} (hs : s ∈ K) :
    akJ epsilon (avJ e coordinate s) := by
  have hcomp := (e.aa6 s hs).comp apV w7
  have hsmooth := eSg
    (G.metric (origin + s / scale)) hcomp scale
  apply hsmooth.congr_cylinder
  intro z hz v w
  have hφ := (apV.contMDiffAt
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hz⟩)).mdifferentiableAt (by simp)
  have he := ((e.aa6 s hs).contMDiffAt
    (hU.mem_nhds (w7 ⟨mem_univ _, hz⟩))).mdifferentiableAt (by simp)
  simp only [avJ, dif_pos hs]
  change scale * (G.metric (origin + s / scale)).inner (e.forward s hs (coordinate z))
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ((e.forward s hs) ∘ coordinate) z v)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ((e.forward s hs) ∘ coordinate) z w) =
    scale * (G.metric (origin + s / scale)).inner (e.forward s hs (coordinate z))
      ((mfderiv (𝓡 3) (𝓡 3) (e.forward s hs) (coordinate z))
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) coordinate z v))
      ((mfderiv (𝓡 3) (𝓡 3) (e.forward s hs) (coordinate z))
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) coordinate z w))
  rw [mfderiv_comp z he hφ]
  rfl
end PoincareMT.nD
end
section
open Set Filter
open scoped Manifold ContDiff Topology BigOperators
open Poincare.Geometry.Riemannian.akh
universe u
namespace PoincareMT.d9
open nD
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
variable {M : Type u} [Qb M]
  [Qd E₃ M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} (N : d9 g)
theorem psY
    (a : M) (q₀ : aZ) (s₀ R : ℝ) (m : ℕ)
    (hs₀ : s₀ ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (ha : N.cO (q₀, s₀) ∈ (extChartAt (𝓡 3) a).source) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ z : e8 in 𝓝 (q₀, s₀),
      z.2 ∈ Icc (-R) R → ∀ j ≤ m,
        ‖iteratedFDeriv ℝ j (fun p : n6 =>
          (extChartAt (𝓡 3) a)
            (N.cO ((chartAt E₂ z.1).symm p.1, p.2))) (0, z.2)‖ ≤ C := by
  let : Fact (Module.finrank ℝ E₃ = 2 + 1) := ⟨by simp⟩
  let φ : E₃ × ℝ → E₃ := (extChartAt (𝓡 3) a) ∘ N.irk
  have hφ : Qh ℝ ∞ φ ((q₀ : E₃), s₀) :=
    N.pr6 a (ne_zero_of_mem_unit_sphere q₀) hs₀
      (by simpa only [N.lM7] using ha)
  obtain ⟨D, hD, nQ⟩ := hφ.lNt m
  choose B hB hBb using fun j : Fin (m + 1) =>
    lNu (E := E₃) (n := 2) 0 R j
  let B₀ : ℝ := max 1 (∑ j : Fin (m + 1), B j)
  have hB₀ : 1 ≤ B₀ := le_max_left _ _
  obtain ⟨C, hC, hcomp⟩ := lNv
    (E := n6) (F := E₃ × ℝ) (G := E₃) m hD hB₀
  have hinc : Qt (fun z : e8 => ((z.1 : E₃), z.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have iJ : ∀ᶠ z : e8 in 𝓝 (q₀, s₀),
      ∀ j ≤ m, ‖iteratedFDeriv ℝ j φ ((z.1 : E₃), z.2)‖ ≤ D :=
    (hinc.continuousAt (x := (q₀, s₀))).tendsto.eventually nQ
  have aIm : ∀ᶠ z : e8 in 𝓝 (q₀, s₀),
      z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    continuous_snd.continuousAt.tendsto.eventually (isOpen_Ioo.mem_nhds hs₀)
  have hmap : ContinuousAt N.cO (q₀, s₀) :=
    (N.acz.contMDiffAt
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hs₀⟩)).continuousAt
  have lC : ∀ᶠ z : e8 in 𝓝 (q₀, s₀),
      N.cO z ∈ (extChartAt (𝓡 3) a).source :=
    hmap.tendsto.eventually ((isOpen_extChartAt_source a).mem_nhds ha)
  refine ⟨C, hC, ?_⟩
  filter_upwards [iJ, aIm, lC] with z hz hzs hzc hs j hj
  let θ : n6 → E₃ × ℝ := fun p =>
    (((chartAt E₂ z.1).symm p.1 : E₃), p.2)
  have hcenter : θ (0, z.2) = ((z.1 : E₃), z.2) := by
    dsimp only [θ]
    rw [a9O]
  have hθ : Qh ℝ ∞ θ (0, z.2) :=
    (wP5 z.1).contDiffAt
  have hφz : Qh ℝ ∞ φ (θ (0, z.2)) := by
    rw [hcenter]
    exact N.pr6 a (ne_zero_of_mem_unit_sphere z.1) hzs
      (by simpa only [N.lM7] using hzc)
  have lNw (l : ℕ) (hl : l ≤ m) :
      ‖iteratedFDeriv ℝ l θ (0, z.2)‖ ≤ B₀ := by
    let i : Fin (m + 1) := ⟨l, Nat.lt_succ_of_le hl⟩
    exact (hBb i z.1 (0, z.2) (by simp) hs).trans
      ((Finset.single_le_sum (fun i _ => hB i) (Finset.mem_univ i)).trans (le_max_right _ _))
  have lNx (l : ℕ) (hl : l ≤ m) :
      ‖iteratedFDeriv ℝ l φ (θ (0, z.2))‖ ≤ D := by
    rw [hcenter]
    exact hz l hl
  have heq : (fun p : n6 => (extChartAt (𝓡 3) a)
      (N.cO ((chartAt E₂ z.1).symm p.1, p.2))) = φ ∘ θ := by
    funext p
    exact congrArg (extChartAt (𝓡 3) a) (N.lM7 _ _).symm
  rw [heq]
  exact hcomp θ φ (0, z.2) hθ hφz lNw lNx j hj
end PoincareMT.d9
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nD
def lQT (T r : ℝ) (hr : 0 < r) : mO where
  domain := Icc (T - r ^ 2) T
  ordConnected := ordConnected_Icc
  nontrivial := ⟨T - r ^ 2, ⟨le_rfl, sub_le_self _ (sq_nonneg r)⟩,
    T, ⟨sub_le_self _ (sq_nonneg r), le_rfl⟩,
    ne_of_lt (sub_lt_self T (sq_pos_of_pos hr))⟩
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
noncomputable def lQU [T2Space M]
    (g : RiemannianMetric n M) (p : M) (r : ℝ) :
    TopologicalSpace.Opens M := ⟨g.ball p r, M04.bcl g p r⟩
variable [T3Space M] [SecondCountableTopology M] [Qk M] [Qq M]
set_option backward.isDefEq.respectTransparency false in
theorem w1b {I : mO} {F : bY n M I.domain}
    (R : asF F.metric I)
    (asq : a0G R.aIM)
    {T r : ℝ} (hT : T ∈ I.domain) (p : M) (hr : 0 < r)
    (C : aI5 (F.metric T) (R.product.slices T).abN
      (R.product.ag2 ⟨T, hT⟩) 1)
    (hI : Icc (T - r ^ 2) T ⊆ I.domain)
    (kq : ∀ s ∈ Icc (T - r ^ 2) T, ∀ q ∈ (F.metric T).ball p r,
      (F.connection s).iQ q ≤ r⁻¹ ^ 2) :
    Nonempty (byh (aY6 R asq) T
      (R.product.ag2 ⟨T, hT⟩ p) r (lQT T r hr)
      (lQU (F.metric T) p r)) := by
  let K := lQT T r hr
  let U := lQU (F.metric T) p r
  let iota := R.product.ag2 ⟨T, hT⟩
  have hK : K.domain ⊆ I.domain := hI
  obtain ⟨eT, heT⟩ := R.product.compatible.fgq
    M I K hK R.product.amx
  obtain ⟨eB, heB⟩ := R.product.compatible.fgr M K eT U
  obtain ⟨gB⟩ := R.product.compatible.d7P U K eB
  let f : U → (R.product.slices T).Point := iota ∘ Subtype.val
  have hf : Qo (𝓡 n) (𝓡 n) ∞ f :=
    iota.contMDiff.comp contMDiff_subtype_val
  refine ⟨{
    radius_pos := hr
    dQ7 := rfl
    aKG := ⟨sub_le_self _ (sq_nonneg r), le_rfl⟩
    embedding := eB
    metric := gB
    aSP := f
    d7Q := iota.toHomeomorph.isEmbedding.comp .subtypeVal
    da4 := ?_
    based := ?_
    ic9 := hf.contMDiffOn
    jAF := ?_
    apC := ?_
  }⟩
  · have he : range f = iota '' (F.metric T).ball p r := by
      ext y
      constructor
      · rintro ⟨z, rfl⟩
        exact ⟨z.val, z.property, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨⟨z, hz⟩, rfl⟩
    exact he.trans (jO8 R.product ⟨T, hT⟩ C p r)
  · intro c
    rw [heB, heT, R.product.bIM]
    exact (R.product.b1d ⟨T, hT⟩ c.val).symm
  · intro c
    change Function.Injective (mfderiv (𝓡 n) (𝓡 n) f c)
    have hd := mfderiv_comp c (iota.contMDiff _ |>.mdifferentiableAt (by simp))
      (contMDiff_subtype_val (n := ∞) c |>.mdifferentiableAt (by simp))
    change mfderiv (𝓡 n) (𝓡 n) f c = _ at hd
    rw [hd]
    exact (iota.mfderivToContinuousLinearEquiv (by simp) c.val).injective.comp
      (Proofs.M11.gxt U c)
  · intro s c
    change bfH R.aIM (eB.tol9 (s, c)) ≤ r⁻¹ ^ 2
    rw [heB, heT, ← w1c R F.connection]
    exact kq s.val s.property c.val c.property
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Topology ENNReal
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M] [T2Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem wLO
    (g : RiemannianMetric n M) (p : M) {R : ℝ} (hR : 0 < R)
    (hcompact : Qi (closure (g.ball p R)))
    (e : Qa ℝ (Fin n) → M)
    (hexp : ∀ v, g.cV p v < R →
      ∃ ε : ℝ, 0 < ε ∧ ∃ γ : ℝ → M,
        g.og γ (Ioo (-ε) (1 + ε)) ∧ γ 0 = p ∧
        Ql (fun t => extChartAt (𝓡 n) p (γ t)) v 0 ∧ γ 1 = e v)
    {q : M} (hq : q ∈ g.ball p R) :
    ∃ v : Qa ℝ (Fin n), g.cV p v < R ∧
      e v = q ∧ ENNReal.ofReal (g.cV p v) = g.edist p q := by
  obtain ⟨ε, hε, γ, hγ, hγ0, hγ1, hmin⟩ :=
    g.cro p q hR hcompact hq
  have hzero : (0 : ℝ) ∈ Ioo (-ε) (1 + ε) := by constructor <;> linarith
  let v := deriv (fun t => extChartAt (𝓡 n) p (γ t)) 0
  have hγv : Ql (fun t => extChartAt (𝓡 n) p (γ t)) v 0 :=
    (hγ.aQV hzero p
      (by simpa only [hγ0] using mem_extChartAt_source p)).1
  have hnorm : ENNReal.ofReal (g.cV p v) = g.edist p q :=
    hγ.bxn hε hγ0 hγv hmin
  have hv : g.cV p v < R := by
    apply (ENNReal.ofReal_lt_ofReal_iff hR).mp
    rw [hnorm]
    exact hq
  obtain ⟨δ, hδ, η, hη, hη0, hηv, hη1⟩ := hexp v hv
  have hγ' : g.og γ (Icc (0 : ℝ) 1) :=
    fun s hs => hγ s ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hη' : g.og η (Icc (0 : ℝ) 1) :=
    fun s hs => hη s ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have j6 := eKp hγ' hη' hγ0 hη0 hγv hηv
  exact ⟨v, hv, hη1.symm.trans (j6.symm.trans hγ1), hnorm⟩
theorem wLP
    (g : RiemannianMetric n M) (p : M) {R : ℝ} (hR : 0 < R)
    (hcompact : Qi (closure (g.ball p R)))
    (e : Qa ℝ (Fin n) → M)
    (hexp : ∀ v, g.cV p v < R →
      ∃ ε : ℝ, 0 < ε ∧ ∃ γ : ℝ → M,
        g.og γ (Ioo (-ε) (1 + ε)) ∧ γ 0 = p ∧
        Ql (fun t => extChartAt (𝓡 n) p (γ t)) v 0 ∧ γ 1 = e v)
    (hbound : ∀ v, g.cV p v < R →
      g.edist p (e v) ≤ ENNReal.ofReal (g.cV p v))
    {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    e '' {v | g.cV p v < r} = g.ball p r := by
  apply Subset.antisymm
  · rintro _ ⟨v, hv, rfl⟩
    exact lt_of_le_of_lt (hbound v (hv.trans_le hrR))
      ((ENNReal.ofReal_lt_ofReal_iff hr).mpr hv)
  · intro q hq
    have hqR : q ∈ g.ball p R := hq.trans_le (ENNReal.ofReal_le_ofReal hrR)
    obtain ⟨v, _, hev, hnorm⟩ :=
      g.wLO p hR hcompact e hexp hqR
    refine ⟨v, ?_, hev⟩
    apply (ENNReal.ofReal_lt_ofReal_iff hr).mp
    rw [hnorm]
    exact hq
theorem lMy
    (g : RiemannianMetric n M) (p : M) {R : ℝ} (hR : 0 < R)
    (hcompact : Qi (closure (g.ball p R))) :
    ∃ e : Qa ℝ (Fin n) → M,
      Qf (𝓡 n) (𝓡 n) ∞ e {v | g.cV p v < R} ∧
      e 0 = p ∧
      Qv (fun v => extChartAt (𝓡 n) p (e v))
        (ContinuousLinearMap.id ℝ (Qa ℝ (Fin n))) 0 ∧
      (∀ v, g.cV p v < R →
        ∃ ε : ℝ, 0 < ε ∧ ∃ γ : ℝ → M,
          g.og γ (Ioo (-ε) (1 + ε)) ∧ γ 0 = p ∧
          Ql (fun t => extChartAt (𝓡 n) p (γ t)) v 0 ∧ γ 1 = e v) ∧
      (∀ v, g.cV p v < R →
        g.edist p (e v) ≤ ENNReal.ofReal (g.cV p v)) ∧
      ∀ r : ℝ, 0 < r → r ≤ R →
        e '' {v | g.cV p v < r} = g.ball p r := by
  have hnorm (v : Qa ℝ (Fin n)) :
      Real.sqrt (g.c7 (extChartAt (𝓡 n) p).symm
        (extChartAt (𝓡 n) p p) v v) = g.cV p v := by
    unfold cV
    rw [g.bHH]
  obtain ⟨e, he, he0, hderiv, ow⟩ :=
    g.kOo p hR hcompact
  simp only [hnorm] at he ow
  have hexp v (hv : g.cV p v < R) :
      ∃ ε : ℝ, 0 < ε ∧ ∃ γ : ℝ → M,
        g.og γ (Ioo (-ε) (1 + ε)) ∧ γ 0 = p ∧
        Ql (fun t => extChartAt (𝓡 n) p (γ t)) v 0 ∧ γ 1 = e v := by
    obtain ⟨ε, hε, γ, hγ, hγ0, hγv, hγ1, _⟩ := ow v hv
    exact ⟨ε, hε, γ, hγ, hγ0, hγv, hγ1⟩
  have hbound v (hv : g.cV p v < R) :
      g.edist p (e v) ≤ ENNReal.ofReal (g.cV p v) := by
    obtain ⟨_, _, _, _, _, _, _, hb⟩ := ow v hv
    exact hb
  exact ⟨e, he, he0, hderiv, hexp, hbound,
    fun _ hr hrR => g.wLP p hR hcompact e hexp hbound hr hrR⟩
end PoincareMT.RiemannianMetric
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold Bundle
namespace PoincareMT.Conjugate
open aOe ah8 abq cen
open aRH Poincare.ODE.Jacobi
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qb M] [T2Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
set_option maxHeartbeats 1000000 in
theorem tuk
    (D : aO g) {q : ℝ → M} {I : Set ℝ}
    {J : (t : ℝ) → Qc (𝓡 n) (q t)} {a b C K : ℝ}
    (ha : a < 0) (hb : 1 < b)
    (hI : IsOpen I) (ow : g.og q I) (hsub : Icc a b ⊆ I)
    (hJ : ∀ t ∈ I, Qh ℝ ∞ (af5 q (q t) J) t)
    (hjac : ∀ t ∈ Icc (0 : ℝ) 1,
      afs g q (afs g q J 1) 1 t =
        -D.curvature (q t) (J t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1))
    (hJ0 : J 0 = 0) (hC : 0 < C)
    (oM : ∀ t ∈ Icc (0 : ℝ) 1,
      g.cV (q t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1) = C)
    (hmin : g.edist (q 0) (q 1) = ENNReal.ofReal C)
    (hK : 0 ≤ K)
    (hsec : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u v : Qc (𝓡 n) (q t),
      -K ≤ D.oH (q t) u v) :
    g.inner (q 1) (afs g q J 1 1) (J 1) ≤
      (1 + K * C ^ 2 / 3) * g.inner (q 1) (J 1) (J 1) := by
  classical
  have hab : a < b := ha.trans (zero_lt_one.trans hb)
  have h01 : Icc (0 : ℝ) 1 ⊆ Ioo a b :=
    fun t ht => ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩
  have avn : Icc (0 : ℝ) 1 ⊆ Icc a b := h01.trans Ioo_subset_Icc_self
  have hq : Qf 𝓘(ℝ, ℝ) (𝓡 n) ∞ q I :=
    fun t ht => (Conjugate.Realization.aVh ow ht).contMDiffWithinAt
  have hqt := fun t ht => hq.contMDiffAt (hI.mem_nhds (show t ∈ I from ht))
  obtain ⟨P, hi, hP, hp⟩ := d2Y g hab hI hq hsub
  let A := coefficient g q P
  let R := fun t => if t ∈ Ioo a b then A t else 0
  let y := fun t => (P t).inverse (J t)
  let v := fun t => (P t).inverse (afs g q J 1 t)
  have hRt (t : ℝ) (ht : t ∈ Ioo a b) : R t = A t := if_pos ht
  have hAt (t : ℝ) (ht : t ∈ Icc a b) (u : Qa ℝ (Fin n)) :
      A t u = (P t).inverse (D.curvature (q t) (P t u)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1)) :=
    djQ D P (mem_extChartAt_source _) (hqt t (hsub ht)) u
  have hRc : Qn R (Icc 0 1) := by
    intro t ht
    have hs := cGb D hI hq (hsub (avn ht))
      (hi t (avn ht)) (fun u => (hP t (avn ht) u).1)
    have heq : R =ᶠ[𝓝 t] A := by
      filter_upwards [isOpen_Ioo.mem_nhds (h01 ht)] with s hs
      exact hRt s hs
    exact (hs.congr_of_eventuallyEq heq).continuousAt.continuousWithinAt
  have hRs : ∀ t, ∀ u w : Qa ℝ (Fin n),
      inner ℝ (R t u) w = inner ℝ u (R t w) := by
    intro t u w
    by_cases ht : t ∈ Ioo a b
    · have ht' := Ioo_subset_Icc_self ht
      rw [hRt t ht, ← hp t ht', ← hp t ht', hAt t ht', hAt t ht',
        (hi t ht').self_apply_inverse, (hi t ht').self_apply_inverse]
      exact g7t D _ _ _ _
    · simp only [R, if_neg ht, zero_apply, inner_zero_left, inner_zero_right]
  have hRn : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u : Qa ℝ (Fin n),
      -(K * C ^ 2) * inner ℝ u u ≤ inner ℝ (R t u) u := by
    intro t ht u
    rw [hRt t (h01 ht), ← hp t (avn ht), ← hp t (avn ht), hAt t (avn ht),
      (hi t (avn ht)).self_apply_inverse]
    let T := mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1
    have kq := D.nPs
      (q t) hK (hsec t ht) (P t u) T
    have hnonneg : 0 ≤ g.inner (q t) T T := by
      by_cases hT : T = 0
      · simp [hT]
      · exact (g.pos (q t) T hT).le
    have hsq := congrArg (fun s : ℝ => s ^ 2) (oM t ht)
    change g.cV (q t) T ^ 2 = C ^ 2 at hsq
    rw [RiemannianMetric.cV, Real.sq_sqrt hnonneg] at hsq
    rw [hsq] at kq
    nlinarith only [kq]
  have hyd (t : ℝ) (ht : t ∈ Icc a b) : Ql y (v t) t :=
    bZL g hab ht hi (hqt t (hsub ht))
      (hP t ht) ((hJ t (hsub ht)).differentiableAt (by simp))
  have hys : Qw ℝ ∞ y (Ioo a b) := by
    intro t ht
    exact (emX (hi t (Ioo_subset_Icc_self ht))
      (hqt t (hsub (Ioo_subset_Icc_self ht)))
      (fun u => (hP t (Ioo_subset_Icc_self ht) u).1)
      (hJ t (hsub (Ioo_subset_Icc_self ht)))).contDiffWithinAt
  have adR : aWV R 0 1 y v := by
    constructor
    · exact fun t ht => (hyd t (avn ht)).hasDerivWithinAt
    · intro t ht
      have hDJ := djR g hI hq hJ
        (hsub (avn ht)) (mem_extChartAt_source _)
      have hd := bZL g hab (avn ht) hi
        (hqt t (hsub (avn ht))) (hP t (avn ht))
        (hDJ.differentiableAt (by simp))
      rw [hjac t ht, map_neg] at hd
      have heq := hAt t (avn ht) ((P t).inverse (J t))
      rw [(hi t (avn ht)).self_apply_inverse] at heq
      rw [← heq, ← hRt t (h01 ht)] at hd
      exact hd.hasDerivWithinAt
  have hy0 : y 0 = 0 := by simp [y, hJ0]
  let W : ℝ → Qa ℝ (Fin n) := y - fun t => t • y 1
  let W' : ℝ → Qa ℝ (Fin n) := v - fun _ => y 1
  let V : ℝ → Qa ℝ (Fin n) := fun t => P t (W t)
  have hWs : Qw ℝ ∞ W (Ioo a b) :=
    hys.sub ((contDiff_id.smul contDiff_const).contDiffOn)
  have hWd (t : ℝ) (ht : t ∈ Icc a b) : deriv W t = W' t := by
    simpa only [W, W', Pi.sub_apply, id_eq, one_smul] using
      ((hyd t ht).sub ((hasDerivAt_id t).smul_const (y 1))).deriv
  have hVs : ∀ t ∈ Ioo a b, Qh ℝ ∞ (af5 q (q t) V) t := by
    intro t ht
    exact d2Z (fun u => (hP t (Ioo_subset_Icc_self ht) u).1)
      (hWs.contDiffAt (isOpen_Ioo.mem_nhds ht))
  have hindex := Realization.fDa g D
    (a := 0) (c := 1 / 2) (b := 1) (by norm_num) (by norm_num)
    isOpen_Ioo h01 (fun t ht => ow t (hsub (Ioo_subset_Icc_self ht)))
    hVs hVs rfl (by simp [V, W, hy0]) (by simp [V, W]) hC oM
    (by simpa only [sub_zero, one_mul] using hmin)
  have heq (t : ℝ) (ht : t ∈ Icc 0 1) :
      a7s g D q V t = a0m R W W' W W' t := by
    rw [e9b D (h01 ht) hi (hqt t (hsub (avn ht)))
      (hP t (avn ht)) (hp t (avn ht))
      (hWs.contDiffAt (isOpen_Ioo.mem_nhds (h01 ht)))]
    simp only [a0m, hWd t (avn ht), hRt t (h01 ht), A]
  have hWc : Qn W (Icc 0 1) := hWs.continuousOn.mono h01
  have d20 : Qn W' (Icc 0 1) := adR.continuousOn_snd.sub continuousOn_const
  have hIc : Qn (a7s g D q V) (Icc 0 1) :=
    (g7u hRc hWc d20 hWc d20).congr
      (fun t ht => heq t ht)
  have hIi : IntervalIntegrable (a7s g D q V) volume 0 1 :=
    hIc.intervalIntegrable_of_Icc zero_le_one
  have bRV : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have bHG : (1 / 2 : ℝ) ≤ 1 := by norm_num
  rw [intervalIntegral.integral_add_adjacent_intervals
    (hIi.mono_set (by
      simpa only [uIcc_of_le bRV, uIcc_of_le zero_le_one] using
        Icc_subset_Icc le_rfl bHG))
    (hIi.mono_set (by
      simpa only [uIcc_of_le bHG, uIcc_of_le zero_le_one] using
        Icc_subset_Icc bRV le_rfl))] at hindex
  have hidx : 0 ≤ aXM R 0 1 W W' W W' := by
    convert hindex using 1
    exact intervalIntegral.integral_congr fun t ht =>
      (heq t (by simpa only [uIcc_of_le zero_le_one] using ht)).symm
  have hbound := adR.tul hRc hRs hRn hy0 hidx
  have ht1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hvP : P 1 (v 1) = afs g q J 1 1 := by
    simp only [v]
    exact (hi 1 (avn ht1)).self_apply_inverse _
  have hyP : P 1 (y 1) = J 1 := by
    simp only [y]
    exact (hi 1 (avn ht1)).self_apply_inverse _
  calc
    g.inner (q 1) (afs g q J 1 1) (J 1) =
        inner ℝ (v 1) (y 1) := by rw [← hvP, ← hyP, hp 1 (avn ht1)]
    _ ≤ (1 + K * C ^ 2 / 3) * inner ℝ (y 1) (y 1) := hbound
    _ = (1 + K * C ^ 2 / 3) * g.inner (q 1) (J 1) (J 1) := by
      rw [← hyP, hp 1 (avn ht1)]
end PoincareMT.Conjugate
end
end
section
noncomputable section
open Set Function
open scoped Manifold ContDiff
namespace PoincareMT
variable {n : ℕ} {M : Type*} [Qb M] [T2Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem ts5
    (g : RiemannianMetric n M)
    {f : Qa ℝ (Fin n) → M} {R C : ℝ}
    (hf : Qf (𝓡 n) (𝓡 n) ∞ f (Metric.ball 0 R))
    (hbij : ∀ x ∈ Metric.ball 0 R, Function.Bijective (mfderiv (𝓡 n) (𝓡 n) f x))
    (jG : ∀ x ∈ Metric.ball 0 R, ∀ w : Qa ℝ (Fin n),
      ‖w‖ / 2 ≤ g.cV (f x) (mfderiv (𝓡 n) (𝓡 n) f x w))
    {c : ℝ → M} (hc : ∀ t ∈ Icc (0 : ℝ) 1, Qp 𝓘(ℝ, ℝ) (𝓡 n) ∞ c t)
    (hC : 0 ≤ C)
    (oM : ∀ t ∈ Icc (0 : ℝ) 1, g.cV (c t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) c t 1) ≤ C)
    (aM0 : c 1 = c 0) (hbase : f 0 = c 0)
    (N : ℕ) (tO : 2 * (N : ℝ) * C < R) :
    ∃ y : Fin (N + 1) → Metric.ball (0 : Qa ℝ (Fin n)) R,
      (y 0 : Qa ℝ (Fin n)) = 0 ∧
      (∀ i, f (y i) = c 0 ∧ ‖(y i : Qa ℝ (Fin n))‖ ≤ 2 * (i : ℝ) * C) ∧
      ∀ i : Fin N, ∃ l : ℝ → Metric.ball (0 : Qa ℝ (Fin n)) R,
        Qn l (Icc 0 1) ∧ l 0 = y i.castSucc ∧ l 1 = y i.succ ∧
        EqOn (fun t => f (l t)) c (Icc 0 1) ∧
        ∀ t ∈ Icc (0 : ℝ) 1,
          ‖(l t : Qa ℝ (Fin n)) - y i.castSucc‖ ≤ 2 * C * t := by
  induction N with
  | zero =>
      have hR : 0 < R := by simpa using tO
      refine ⟨fun _ => ⟨0, by simpa using hR⟩, rfl, ?_, ?_⟩
      · intro i
        have hi : i = 0 := by ext; omega
        subst i
        exact ⟨hbase, by simp⟩
      · exact Fin.elim0
  | succ N ih =>
      have aeH : 2 * (N : ℝ) * C < R := by
        have : (N : ℝ) ≤ (N + 1 : ℕ) := by exact_mod_cast Nat.le_succ N
        nlinarith
      obtain ⟨y, hzero, hy, aDQ⟩ := ih aeH
      have ts6 : ‖(y (Fin.last N) : Qa ℝ (Fin n))‖ + 2 * C < R := by
        have h := (hy (Fin.last N)).2
        simp only [Fin.val_last] at h
        push_cast at tO
        nlinarith
      obtain ⟨l, hl, hlzero, fcb, dko⟩ :=
        kUD g hf hbij jG hc hC oM
          (y (Fin.last N)) (hy (Fin.last N)).1 ts6
      refine ⟨Fin.snoc y (l 1), ?_, ?_, ?_⟩
      · simpa using hzero
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [Fin.snoc_last, Fin.val_last]
          refine ⟨(fcb (by simp)).trans aM0, ?_⟩
          have h := (hy (Fin.last N)).2
          have hb := dko 1 (by simp)
          have ht := norm_add_le
            ((l 1 : Qa ℝ (Fin n)) - y (Fin.last N))
            (y (Fin.last N) : Qa ℝ (Fin n))
          rw [sub_add_cancel] at ht
          simp only [Fin.val_last, mul_one] at h hb
          push_cast
          nlinarith
        · simpa only [Fin.snoc_castSucc, Fin.val_castSucc] using hy j
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · refine ⟨l, hl, ?_, ?_, fcb, ?_⟩
          · simpa only [Fin.snoc_castSucc] using hlzero
          · simp
          · simpa only [Fin.snoc_castSucc] using dko
        · obtain ⟨k, hk, bIa, djw, hJ8, bV5⟩ := aDQ j
          refine ⟨k, hk, ?_, ?_, hJ8, ?_⟩
          · simpa only [Fin.snoc_castSucc] using bIa
          · simpa only [← Fin.castSucc_succ, Fin.snoc_castSucc] using djw
          · simpa only [Fin.snoc_castSucc] using bV5
theorem tsu
    (g : RiemannianMetric n M)
    {f : Qa ℝ (Fin n) → M} {R : ℝ}
    (hf : Qf (𝓡 n) (𝓡 n) ∞ f (Metric.ball 0 R))
    (hbij : ∀ x ∈ Metric.ball 0 R, Function.Bijective (mfderiv (𝓡 n) (𝓡 n) f x))
    (jG : ∀ x ∈ Metric.ball 0 R, ∀ w : Qa ℝ (Fin n),
      ‖w‖ / 2 ≤ g.cV (f x) (mfderiv (𝓡 n) (𝓡 n) f x w))
    (v : Qa ℝ (Fin n)) (aqe : f v = f 0)
    (oM : ∀ t ∈ Icc (0 : ℝ) 1,
      g.cV (f (t • v))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun u : ℝ => f (u • v)) t 1) ≤ ‖v‖)
    (N : ℕ) (hN : 0 < N) (tO : 2 * (N : ℝ) * ‖v‖ < R) :
    ∃ y : Fin (N + 1) → Metric.ball (0 : Qa ℝ (Fin n)) R,
      (y 0 : Qa ℝ (Fin n)) = 0 ∧
      (y ⟨1, by omega⟩ : EuclideanSpace ℝ (Fin n)) = v ∧
      (∀ i, f (y i) = f 0 ∧ ‖(y i : Qa ℝ (Fin n))‖ ≤ 2 * (i : ℝ) * ‖v‖) ∧
      ∀ i : Fin N, ∃ l : ℝ → Metric.ball (0 : Qa ℝ (Fin n)) R,
        Qn l (Icc 0 1) ∧ l 0 = y i.castSucc ∧ l 1 = y i.succ ∧
        EqOn (fun t => f (l t)) (fun t : ℝ => f (t • v)) (Icc 0 1) ∧
        ∀ t ∈ Icc (0 : ℝ) 1,
          ‖(l t : Qa ℝ (Fin n)) - y i.castSucc‖ ≤ 2 * ‖v‖ * t := by
  have hN' : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hvR : ‖v‖ < R := by nlinarith [norm_nonneg v]
  have htmem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : t • v ∈ Metric.ball 0 R := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg v)).trans_lt (by simpa using hvR)
  have hc (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      Qp 𝓘(ℝ, ℝ) (𝓡 n) ∞ (fun u : ℝ => f (u • v)) t :=
    (hf.contMDiffAt (Metric.isOpen_ball.mem_nhds (htmem t ht))).comp t
      (contMDiffAt_iff_contDiffAt.mpr (by fun_prop))
  obtain ⟨y, hyzero, hy, aDQ⟩ := ts5 g hf hbij jG hc
    (norm_nonneg v) oM (by simpa using aqe) (by simp) N tO
  refine ⟨y, hyzero, ?_, ?_, aDQ⟩
  · let i : Fin N := ⟨0, hN⟩
    obtain ⟨l, hl, hlzero, hJ7, fcb, _⟩ := aDQ i
    let B := Metric.ball (0 : Qa ℝ (Fin n)) R
    let F := B.domRestrict f
    let k : C(unitInterval, B) :=
      ⟨fun t => l t, hl.comp_continuous continuous_subtype_val (fun t => t.property)⟩
    let r : C(unitInterval, B) :=
      ⟨fun t => ⟨(t : ℝ) • v, htmem t t.property⟩,
        (continuous_subtype_val.smul continuous_const).subtype_mk _⟩
    have hzero : k 0 = r 0 := by
      apply Subtype.ext
      change (l 0 : EuclideanSpace ℝ (Fin n)) = (0 : ℝ) • v
      rw [hlzero, show i.castSucc = 0 from Fin.ext rfl, zero_smul]
      exact hyzero
    have heq := (T2Space.isSeparatedMap F).eq_of_comp_eq
      (fca Metric.isOpen_ball hf hbij).isLocallyInjective
      k.continuous r.continuous (funext fun t => fcb t.property) 0 hzero
    have j6 := congrArg Subtype.val (congrFun heq 1)
    change (l 1 : EuclideanSpace ℝ (Fin n)) = (1 : ℝ) • v at j6
    rw [hJ7, one_smul] at j6
    exact j6
  · simpa only [zero_smul] using hy
end PoincareMT
end
end
section
noncomputable section
open Set Filter Function
open scoped Manifold ContDiff Topology
namespace PoincareMT
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem ts7
    {f h : Qa ℝ (Fin n) → M}
    {d : Qa ℝ (Fin n) → Qa ℝ (Fin n)}
    {U : Set (Qa ℝ (Fin n))} {x : Qa ℝ (Fin n)}
    (hU : IsOpen U) (hf : Qf (𝓡 n) (𝓡 n) ∞ f U)
    (hbij : ∀ y ∈ U, Function.Bijective (mfderiv (𝓡 n) (𝓡 n) f y))
    (hdx : d x ∈ U) (hd : ContinuousAt d x)
    (hh : Qp (𝓡 n) (𝓡 n) ∞ h x)
    (r8 : (f ∘ d) =ᶠ[𝓝 x] h) : Qh ℝ ∞ d x := by
  obtain ⟨e, hde, _, heq, _, hes⟩ := cOn hU hf hbij hdx
  have hhx : h x ∈ e.target := by
    rw [← r8.self_of_nhds]
    change f (d x) ∈ e.target
    rw [← heq hde]
    exact e.map_source hde
  have hs : Qh ℝ ∞ (e.symm ∘ h) x := contMDiffAt_iff_contDiffAt.mp
    ((hes.contMDiffAt (e.open_target.mem_nhds hhx)).comp x hh)
  apply hs.congr_of_eventuallyEq
  filter_upwards [hd.preimage_mem_nhds (e.open_source.mem_nhds hde), r8] with y hy hpy
  change d y = e.symm (h y)
  rw [← hpy]
  change d y = e.symm (f (d y))
  rw [← heq hy, e.left_inv hy]
theorem tsv [T2Space M]
    (g : RiemannianMetric n M)
    {f : EuclideanSpace ℝ (Fin n) → M} {R : ℝ}
    (hf : ContMDiffOn (𝓡 n) (𝓡 n) ∞ f (Metric.ball 0 R))
    (hbij : ∀ x ∈ Metric.ball 0 R, Function.Bijective (mfderiv (𝓡 n) (𝓡 n) f x))
    (jG : ∀ x ∈ Metric.ball 0 R, ∀ w : EuclideanSpace ℝ (Fin n),
      ‖w‖ / 2 ≤ g.cV (f x) (mfderiv (𝓡 n) (𝓡 n) f x w))
    (oM : ∀ v ∈ Metric.ball 0 R, ∀ t ∈ Icc (0 : ℝ) 1,
      g.cV (f (t • v))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun u : ℝ => f (u • v)) t 1) ≤ ‖v‖)
    (x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) (hx : f x = f 0) :
    let U := {v : EuclideanSpace ℝ (Fin n) | ‖(x : EuclideanSpace ℝ (Fin n))‖ + 2 * ‖v‖ < R}
    ∃ d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      ContDiffOn ℝ ∞ d U ∧ MapsTo d U (Metric.ball 0 R) ∧
      EqOn (f ∘ d) f U ∧ d 0 = x ∧
      (∀ v ∈ U, ‖d v - x‖ ≤ 2 * ‖v‖) ∧
      ((x : EuclideanSpace ℝ (Fin n)) ≠ 0 → ∀ v ∈ U, d v ≠ v) := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin n)
  let U := {v : E | ‖(x : E)‖ + 2 * ‖v‖ < R}
  obtain ⟨D, ts8, bfd, _, hD0, a90⟩ :=
    ts9 g hf hbij jG oM x hx
  let d : E → E := fun v => if hv : v ∈ U then D ⟨v, hv⟩ else x
  have hd (v : E) (hv : v ∈ U) : d v = D ⟨v, hv⟩ := dif_pos hv
  have hU : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  have hcont : ContinuousOn d U := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hD : Continuous (fun v : U => (D v : E)) :=
      continuous_subtype_val.comp D.continuous
    exact hD.congr fun v => (hd v v.property).symm
  have r8 : EqOn (f ∘ d) f U := by
    intro v hv
    change f (d v) = f v
    rw [hd v hv]
    exact ts8 ⟨v, hv⟩
  have hmem : MapsTo d U (Metric.ball 0 R) := by
    intro v hv
    rw [hd v hv]
    exact (D ⟨v, hv⟩).property
  have hzero : (0 : E) ∈ U := by
    simpa only [U, mem_ofPred_eq, norm_zero, mul_zero, add_zero, Metric.mem_ball,
      dist_zero_right] using x.property
  refine ⟨d, ?_, hmem, r8, ?_, ?_, ?_⟩
  · intro v hv
    have hvR : v ∈ Metric.ball 0 R := by
      rw [Metric.mem_ball, dist_zero_right]
      have hv' : ‖(x : E)‖ + 2 * ‖v‖ < R := hv
      linarith [norm_nonneg (x : E), norm_nonneg v]
    exact (ts7 Metric.isOpen_ball hf hbij (hmem hv)
      (hcont.continuousAt (hU.mem_nhds hv))
      (hf.contMDiffAt (Metric.isOpen_ball.mem_nhds hvR))
      (r8.eventuallyEq_of_mem (hU.mem_nhds hv))).contDiffWithinAt
  · rw [hd 0 hzero]
    exact congrArg Subtype.val (hD0 ⟨0, hzero⟩ rfl)
  · intro v hv
    rw [hd v hv]
    exact bfd ⟨v, hv⟩
  · intro aF3 v hv
    rw [hd v hv]
    exact a90 aF3 ⟨v, hv⟩
theorem trT
    (g : RiemannianMetric n M)
    {f : Qa ℝ (Fin n) → M}
    {d : Qa ℝ (Fin n) → Qa ℝ (Fin n)}
    {x : Qa ℝ (Fin n)}
    (hf : Qu (𝓡 n) (𝓡 n) f (d x))
    (hd : DifferentiableAt ℝ d x)
    (r8 : (f ∘ d) =ᶠ[𝓝 x] f)
    (v w : Qa ℝ (Fin n)) :
    g.c7 f (d x) (fderiv ℝ d x v) (fderiv ℝ d x w) =
      g.c7 f x v w := by
  have hchain := mfderiv_comp x hf hd.mdifferentiableAt
  rw [r8.mfderiv_eq, mfderiv_eq_fderiv] at hchain
  have hv := congrArg (fun A : Qa ℝ (Fin n) →L[ℝ]
    Qa ℝ (Fin n) => A v) hchain
  have hw := congrArg (fun A : Qa ℝ (Fin n) →L[ℝ]
    Qa ℝ (Fin n) => A w) hchain
  simp only [ContinuousLinearMap.comp_apply, TangentSpace] at hv hw
  change g.inner (f (d x))
    (mfderiv (𝓡 n) (𝓡 n) f (d x) (fderiv ℝ d x v))
    (mfderiv (𝓡 n) (𝓡 n) f (d x) (fderiv ℝ d x w)) =
      g.inner (f x) (mfderiv (𝓡 n) (𝓡 n) f x v) (mfderiv (𝓡 n) (𝓡 n) f x w)
  simp only [TangentSpace]
  rw [← hv, ← hw]
  exact congrArg (fun p : M => g.inner p
    (show EuclideanSpace ℝ (Fin n) from mfderiv (𝓡 n) (𝓡 n) f x v)
    (show EuclideanSpace ℝ (Fin n) from mfderiv (𝓡 n) (𝓡 n) f x w)) r8.self_of_nhds
end PoincareMT
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal Bundle
namespace PoincareMT.RiemannianMetric
private theorem oaX
    {n : ℕ} (g h : RiemannianMetric n (Qa ℝ (Fin n)))
    {C : ℝ} (hC : 0 < C)
    (hbound : ∀ x v : Qa ℝ (Fin n),
      h.cV x v ≤ C * g.cV x v) (x y : Qa ℝ (Fin n)) :
    h.edist x y ≤ ENNReal.ofReal C * g.edist x y := by
  let r := (g.edist x y).toReal + 1
  have hr : 0 < r := by dsimp [r]; positivity
  apply fDc g h x r C hr hC
    (fun z _ v => hbound z v)
  · change g.edist x x < ENNReal.ofReal r
    have hself : g.edist x x = 0 := by
      let : Bundle.RiemannianBundle
          (Qc (𝓡 n) : Qa ℝ (Fin n) → Type _) :=
        ⟨g.toRiemannianMetric⟩
      exact Manifold.riemannianEDist_self
    rw [hself]
    exact ENNReal.ofReal_pos.mpr hr
  · change g.edist x y < ENNReal.ofReal r
    rw [← ENNReal.ofReal_toReal (g.edist_ne_top x y)]
    apply (ENNReal.ofReal_lt_ofReal_iff hr).mpr
    dsimp [r]
    linarith
@[simp] theorem epf {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    (aFI n).edist x y = EDist.edist x y :=
  (IsRiemannianManifold.out (I := 𝓡 n) x y).symm
theorem eKC
    {n : ℕ} (G : RiemannianMetric n (Qa ℝ (Fin n)))
    (hbound : ∀ x v : Qa ℝ (Fin n),
      ‖v‖ / 2 ≤ G.cV x v ∧ G.cV x v ≤ 3 * ‖v‖ / 2)
    (x y : Qa ℝ (Fin n)) :
    ENNReal.ofReal (‖y - x‖ / 2) ≤ G.edist x y ∧
      G.edist x y ≤ ENNReal.ofReal (3 * ‖y - x‖ / 2) := by
  have hlo := oaX G (aFI n)
    (by norm_num : (0 : ℝ) < 2) (fun x v => by
      rw [dMG]
      linarith [(hbound x v).1]) x y
  have hhi := oaX (aFI n) G
    (by norm_num : (0 : ℝ) < 3 / 2) (fun x v => by
      rw [dMG]
      nlinarith only [(hbound x v).2]) x y
  have he : (aFI n).edist x y = ENNReal.ofReal ‖y - x‖ := by
    rw [epf, edist_dist, dist_eq_norm, norm_sub_rev]
  rw [he] at hlo hhi
  constructor
  · rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply (ENNReal.div_le_iff (by norm_num) ENNReal.ofReal_ne_top).mpr
    simpa only [mul_comm] using hlo
  · convert hhi using 1
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    congr 1
    ring
theorem tsJ
    {n : ℕ} (G : RiemannianMetric n (Qa ℝ (Fin n)))
    (hbound : ∀ x v : Qa ℝ (Fin n),
      ‖v‖ / 2 ≤ G.cV x v ∧ G.cV x v ≤ 3 * ‖v‖ / 2)
    (x : Qa ℝ (Fin n)) (R : ℝ) :
    Qi (closure (G.ball x R)) := by
  have hsub : G.ball x R ⊆ Metric.closedBall x (2 * R) := by
    intro y hy
    have hd := (G.eKC hbound x y).1.trans_lt hy
    have hr : ‖y - x‖ / 2 < R :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mp hd
    rw [Metric.mem_closedBall, dist_eq_norm]
    linarith
  exact (isCompact_closedBall x (2 * R)).of_isClosed_subset isClosed_closure
    (closure_minimal hsub Metric.isClosed_closedBall)
theorem tss
    {n : ℕ} (G : RiemannianMetric n (Qa ℝ (Fin n)))
    (hbound : ∀ x v : Qa ℝ (Fin n),
      ‖v‖ / 2 ≤ G.cV x v ∧ G.cV x v ≤ 3 * ‖v‖ / 2)
    (x y : Qa ℝ (Fin n)) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ γ : ℝ → Qa ℝ (Fin n),
      G.og γ (Ioo (-ε) (1 + ε)) ∧ γ 0 = x ∧ γ 1 = y ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        G.edist (γ s) (γ t) = ENNReal.ofReal |s - t| * G.edist x y) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ ≤ ‖x‖ + 3 * ‖y - x‖ := by
  let R := 3 * ‖y - x‖ / 2 + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hy : y ∈ G.ball x R := by
    have h := (G.eKC hbound x y).2
    exact h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by
      dsimp [R]
      linarith))
  obtain ⟨ε, hε, γ, hγ, hγ0, hγ1, hmin⟩ :=
    G.cro x y hR
      (G.tsJ hbound x R) hy
  refine ⟨ε, hε, γ, hγ, hγ0, hγ1, hmin, ?_⟩
  intro t ht
  have hdist := hmin 0 (by simp) t ht
  rw [hγ0, zero_sub, abs_neg, abs_of_nonneg ht.1] at hdist
  have dOh : ENNReal.ofReal t ≤ 1 := by
    simpa using ENNReal.ofReal_le_ofReal ht.2
  have tsK : G.edist x (γ t) ≤ G.edist x y := by
    rw [hdist]
    exact mul_le_of_le_one_left' dOh
  have nW := (G.eKC hbound x (γ t)).1
  have tW := (G.eKC hbound x y).2
  have hnorm : ‖γ t - x‖ / 2 ≤ 3 * ‖y - x‖ / 2 :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (nW.trans (tsK.trans tW))
  have htri := norm_add_le (γ t - x) x
  rw [sub_add_cancel] at htri
  linarith
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
set_option maxHeartbeats 800000
open Set Filter
open scoped Topology ContDiff Manifold
namespace PoincareMT.RiemannianMetric
open abq ah8 aOe
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ}
  {g : RiemannianMetric n (Qa ℝ (Fin n))}
theorem oau
    (afr : ∀ x w : Qa ℝ (Fin n), g.inner x x w = inner ℝ x w)
    (v : Qa ℝ (Fin n)) :
    g.og (fun r : ℝ => r • v) univ := by
  have hB : Qg ℝ ∞ g.jd :=
    contDiff_iff_contDiffAt.mpr g.afL
  have hΓ (r : ℝ) : ajp g.jd (r • v) v v = 0 :=
    fE8 hB g.akx g.symm afr v r
  have hcoeff : g.c7 id = g.jd := by
    ext x a b
    simp only [c7, mfderiv_id, jd]
    rfl
  intro t _
  refine ⟨0, (fun r => r • v), (fun _ => v), Filter.Eventually.of_forall ?_⟩
  intro r
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, id_eq, PartialEquiv.refl_target, mem_univ,
    hcoeff, hΓ, neg_zero, true_and]
  exact ⟨by simpa only [id_eq, one_smul] using (hasDerivAt_id r).smul_const v,
    hasDerivAt_const r v⟩
theorem trH
    (D : aO g)
    (afr : ∀ x w : Qa ℝ (Fin n), g.inner x x w = inner ℝ x w)
    (hnorm : ∀ a b : Qa ℝ (Fin n), g.inner 0 a b = inner ℝ a b)
    {K : ℝ} {x : Qa ℝ (Fin n)}
    (hxr : ‖x‖ ≤ Poincare.ODE.Jacobi.a5b K / 4)
    (kq : ∀ r ∈ Icc (0 : ℝ) 1, D.iQ (r • x) ≤ K)
    (w : Qa ℝ (Fin n)) :
    ‖w‖ ^ 2 / 2 ≤ g.inner x
      (w + ajp g.jd x x w) w := by
  let q : ℝ → Qa ℝ (Fin n) := fun r => r • x
  let J : (r : ℝ) → Qc (𝓡 n) (q r) := fun r => r • w
  have hq : Qf 𝓘(ℝ, ℝ) (𝓡 n) ∞ q univ :=
    contMDiffOn_iff_contDiffOn.mpr (by dsimp [q]; fun_prop)
  have hJ : ∀ r ∈ (univ : Set ℝ),
      Qh ℝ ∞ (af5 q (q r) J) r := by
    intro r _
    change ContDiffAt ℝ ∞ (fun s => mfderiv (𝓡 n) (𝓡 n) id (q s) (J s)) r
    simp only [mfderiv_id]
    change ContDiffAt ℝ ∞ J r
    dsimp [J]
    fun_prop
  have hjac : ∀ r ∈ (univ : Set ℝ),
      afs g q (afs g q J 1) 1 r =
        -D.curvature (q r) (J r) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q r 1)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q r 1) := by
    intro r _
    have hj := eJo g D isOpen_univ isOpen_univ (mem_univ 0)
      (u := fun z : ℝ × ℝ => z.2 • (x + z.1 • w))
      (contMDiffOn_iff_contDiffOn.mpr (by fun_prop))
      (fun s _ => oau afr (x + s • w)) (mem_univ r)
    have trI (r : ℝ) :
        mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun s : ℝ => r • (x + s • w)) 0 1 = r • w := by
      rw [mfderiv_eq_fderiv]
      change fderiv ℝ (fun s : ℝ => r • (x + s • w)) 0 (1 : ℝ) = r • w
      rw [fderiv_eq_smul_deriv, one_smul]
      change deriv (fun s : ℝ => r • (x + s • w)) 0 = r • w
      have hd : Ql (fun s : ℝ => r • (x + s • w)) (r • w) 0 := by
        convert! ((hasDerivAt_const (0 : ℝ) x).add
          ((hasDerivAt_id (0 : ℝ)).smul_const w)).const_smul r using 1
        simp
      exact hd.deriv
    dsimp only at hj
    rw [show x + (0 : ℝ) • w = x by simp] at hj
    change afs g q
      (afs g q
        (fun r => mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun s : ℝ => r • (x + s • w)) 0 1) 1) 1 r +
      D.curvature (q r)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun s : ℝ => r • (x + s • w)) 0 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q r 1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q r 1) = 0 at hj
    simp only [trI] at hj
    exact eq_neg_of_add_eq_zero_left hj
  have oM (r : ℝ) (_hr : r ∈ Icc (0 : ℝ) 1) :
      g.cV (q r) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q r 1) = ‖x‖ := by
    have hg := oau afr x
    have hzero : g.cV (q 0) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q 0 1) = ‖x‖ := by
      rw [mfderiv_eq_fderiv]
      change g.cV (q 0) (fderiv ℝ q 0 (1 : ℝ)) = ‖x‖
      rw [fderiv_eq_smul_deriv, one_smul]
      have hd : Ql q x 0 := by
        simpa only [q, id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const x
      rw [hd.deriv]
      change Real.sqrt (g.inner (0 • x) x x) = ‖x‖
      rw [zero_smul, hnorm, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg x)]
    have hconst (s : ℝ) := hg.b8X (mem_univ s)
    have heq := isOpen_univ.is_const_of_deriv_eq_zero isPreconnected_univ
      (fun r _ => (hconst r).differentiableAt.differentiableWithinAt)
      (fun r _ => (hconst r).deriv) (mem_univ r) (mem_univ 0)
    exact heq.trans hzero
  have h := fa6.trJ D
    isOpen_univ hq hJ (subset_univ _) hjac kq oM hxr
    (show J 0 = 0 by simp [J])
  have hD0 : afs g q J 1 0 = w := by
    rw [aO.c76, aco]
    have hd : Ql J w 0 := by
      simpa only [J, id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const w
    simp only [fderiv_eq_smul_deriv, one_smul, hd.deriv, J, zero_smul, map_zero, add_zero]
  have hD1 : afs g q J 1 1 =
      w + ajp g.jd x x w := by
    rw [aO.c76]
    change aco (aaZ g.jd)
      (fun r : ℝ => r • x) (fun r : ℝ => r • w) 1 1 = _
    exact trB _ _ _
  rw [hD0, hD1] at h
  change g.cV (q 0) w ^ 2 / 2 ≤
    g.inner (q 1) (w + ajp g.jd x x w) (J 1) at h
  have hzero : g.cV (q 0) w = ‖w‖ := by
    change Real.sqrt (g.inner (0 • x) w w) = ‖w‖
    rw [zero_smul, hnorm, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg w)]
  rw [hzero] at h
  change ‖w‖ ^ 2 / 2 ≤ g.inner (1 • x)
    (w + ajp g.jd x x w) (1 • w) at h
  have hbase := congrArg (fun z : Qa ℝ (Fin n) =>
    g.inner z (w + ajp g.jd x x w) w)
    (one_smul ℝ x)
  simp only [one_smul] at h
  exact h.trans_eq hbase
theorem og.oav
    (D : aO g)
    (afr : ∀ x w : Qa ℝ (Fin n), g.inner x x w = inner ℝ x w)
    (hnorm : ∀ a b : Qa ℝ (Fin n), g.inner 0 a b = inner ℝ a b)
    {K : ℝ} {u : ℝ → Qa ℝ (Fin n)} {I : Set ℝ}
    (ow : g.og u I) (hI : IsOpen I) {t : ℝ} (ht : t ∈ I)
    (hut : ‖u t‖ ≤ Poincare.ODE.Jacobi.a5b K / 4)
    (kq : ∀ r ∈ Icc (0 : ℝ) 1, D.iQ (r • u t) ≤ K) :
    ‖deriv u t‖ ^ 2 ≤ (deriv^[2] (fun s => ‖u s‖ ^ 2)) t := by
  rw [ow.jnw hI ht
    (Filter.Eventually.of_forall afr)]
  have h := trH D afr hnorm hut kq (deriv u t)
  linarith
end PoincareMT.RiemannianMetric
end
end
section
open Set Filter
open scoped Manifold ContDiff Topology
namespace Poincare
theorem oa3
    {n : ℕ} {M : Type*} [Qb M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    {f : Qa ℝ (Fin n) × Qa ℝ (Fin n) → M}
    {z : Qa ℝ (Fin n) × Qa ℝ (Fin n)}
    (hf : Qp
      𝓘(ℝ, Qa ℝ (Fin n) × Qa ℝ (Fin n)) (𝓡 n) ∞ f z)
    (hinj : Function.Injective (mfderiv (𝓡 n) (𝓡 n) (fun v => f (z.1, v)) z.2)) :
    ∃ U ∈ 𝓝 z, InjOn (fun y => (y.1, f y)) U := by
  let E := Qa ℝ (Fin n)
  let φ : E × E → E := fun y => extChartAt (𝓡 n) (f z) (f y)
  have hφ : Qh ℝ ∞ φ z := by
    exact contMDiffAt_iff_contDiffAt.mp (contMDiffAt_extChartAt.comp z hf)
  have sO : Qp (𝓡 n) (𝓡 n) ∞ (fun v => f (z.1, v)) z.2 := by
    exact hf.comp z.2 (contMDiffAt_iff_contDiffAt.mpr
      (contDiffAt_const.prodMk contDiffAt_id))
  have hder : mfderiv (𝓡 n) (𝓡 n) (fun v => f (z.1, v)) z.2 =
      fderiv ℝ (fun v => φ (z.1, v)) z.2 := by
    rw [mfderiv, if_pos (sO.mdifferentiableAt (by simp))]
    simp [φ, writtenInExtChartAt, Function.comp_def]
    rfl
  let T := fderiv ℝ φ z
  have hT : HasFDerivAt φ T z := (hφ.differentiableAt (by simp)).hasFDerivAt
  have hσ : Qv (fun v : E => (z.1, v)) (ContinuousLinearMap.inr ℝ E E) z.2 := by
    convert! (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2) using 1
  have ttz : fderiv ℝ (fun v => φ (z.1, v)) z.2 =
      T.comp (ContinuousLinearMap.inr ℝ E E) := by
    have hT' : Qv φ T (z.1, z.2) := hT
    exact (hT'.comp z.2 hσ).fderiv
  have hB : Function.Injective (T.comp (ContinuousLinearMap.inr ℝ E E)) := by
    rwa [hder, ttz] at hinj
  let A : E × E →L[ℝ] E × E := (ContinuousLinearMap.fst ℝ E E).prod T
  have hA : Function.Injective A := by
    apply (LinearMap.ker_eq_bot).mp
    apply le_antisymm
    · intro u hu
      have hu0 : A u = 0 := hu
      have hfst : u.1 = 0 := congrArg Prod.fst hu0
      have aGz : T u = 0 := congrArg Prod.snd hu0
      have hsnd : u.2 = 0 := by
        apply hB
        change T (0, u.2) = T (0, 0)
        have he : (0, u.2) = u := Prod.ext hfst.symm rfl
        rw [he]
        change T u = T (0 : E × E)
        rw [map_zero]
        exact aGz
      exact show u = 0 from Prod.ext hfst hsnd
    · exact bot_le
  have hK8 : Function.Surjective A :=
    (LinearMap.injective_iff_surjective (f := A.toLinearMap)).mp hA
  let A' := ContinuousLinearEquiv.ofBijective A
    (LinearMap.ker_eq_bot.mpr hA) (LinearMap.range_eq_top.mpr hK8)
  let F : E × E → E × E := fun y => (y.1, φ y)
  have hF : Qh ℝ ∞ F z := contDiffAt_fst.prodMk hφ
  have hFd : Qv F (A' : E × E →L[ℝ] E × E) z :=
    (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.prodMk hT
  let e := hF.toOpenPartialHomeomorph F hFd (by simp)
  refine ⟨e.source, e.open_source.mem_nhds
    (hF.mem_toOpenPartialHomeomorph_source hFd (by simp)), ?_⟩
  intro x hx y hy heq
  apply e.injOn hx hy
  change F x = F y
  have hfst : x.1 = y.1 := congrArg (fun t : E × M => t.1) heq
  have hsnd : f x = f y := congrArg (fun t : E × M => t.2) heq
  exact Prod.ext hfst (congrArg (fun q => extChartAt (𝓡 n) (f z) q) hsnd)
end Poincare
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology Bundle ENNReal
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem aLd
    (g : RiemannianMetric n M) (hc : mC g) (p : M) (R : ℝ) :
    Qi (closure (g.ball p R)) := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qr (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  apply (g.aEl hc p R).of_isClosed_subset
    isClosed_closure
  apply closure_minimal (fun q (hq : g.edist p q < ENNReal.ofReal R) => hq.le)
  exact isClosed_le (continuous_const.edist continuous_id) continuous_const
theorem fGW
    (g : RiemannianMetric n M) (hc : mC g) (p : M)
    {R : ℝ} (hR : 0 < R) :
    let E := EuclideanSpace ℝ (Fin n)
    let c := extChartAt (𝓡 n) p
    ∃ L : E ≃L[ℝ] E, ∃ e : E → M,
      (∀ v w, g.c7 c.symm (c p) (L v) (L w) = inner ℝ v w) ∧
      ContMDiffOn (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R) ∧ e 0 = p ∧
      HasFDerivAt (fun v => c (e v)) L.toContinuousLinearMap 0 ∧
      ∀ v ∈ Metric.ball 0 R,
        g.og (fun t : ℝ => e (t • v))
          {t : ℝ | t • v ∈ Metric.ball 0 R} ∧
        ∀ t ∈ Icc (0 : ℝ) 1,
          g.cV (e (t • v))
            (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) (fun u : ℝ => e (u • v)) t 1) = ‖v‖ ∧
          g.edist p (e (t • v)) ≤ ENNReal.ofReal ‖v‖ * ENNReal.ofReal t :=
  g.dMs p hR
    (g.aLd hc p R)
theorem bzJ [PreconnectedSpace M]
    (g : RiemannianMetric n M) (hc : mC g) (p x : M) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ γ : ℝ → M,
      g.og γ (Ioo (-ε) (1 + ε)) ∧
      γ 0 = p ∧ γ 1 = x ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        g.edist (γ s) (γ t) = ENNReal.ofReal |s - t| * g.edist p x := by
  let R := (g.edist p x).toReal + 1
  have hR : 0 < R := by dsimp [R]; positivity
  apply g.cro p x hR
    (g.aLd hc p R)
  change g.edist p x < ENNReal.ofReal R
  rw [← ENNReal.ofReal_toReal (g.edist_ne_top p x)]
  exact (ENNReal.ofReal_lt_ofReal_iff hR).mpr (by dsimp [R]; linarith)
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold Bundle NNReal
namespace PoincareMT.hIy
open aOe ah8 abq cen
open Poincare.ODE.Jacobi
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
set_option maxHeartbeats 1000000 in
theorem trv
    (D : aO g) {q : ℝ → M} {I : Set ℝ}
    {J : (t : ℝ) → Qc (𝓡 n) (q t)} {a b : ℝ}
    (ha : a < 0) (hb : 1 < b)
    (hI : IsOpen I) (hq : Qf 𝓘(ℝ, ℝ) (𝓡 n) ∞ q I)
    (hsub : Icc a b ⊆ I)
    (hJ : ∀ t ∈ I, Qh ℝ ∞ (af5 q (q t) J) t)
    (hjac : ∀ t ∈ Icc (0 : ℝ) 1,
      afs g q (afs g q J 1) 1 t =
        -D.curvature (q t) (J t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1))
    (hJ1 : J 1 = 0) (eKx : afs g q J 1 1 = 0) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      J t = 0 ∧ afs g q J 1 t = 0 := by
  classical
  have hab : a < b := ha.trans (zero_lt_one.trans hb)
  have h01 : Icc (0 : ℝ) 1 ⊆ Icc a b :=
    fun t ht => ⟨ha.le.trans ht.1, ht.2.trans hb.le⟩
  have hqt := fun t ht => hq.contMDiffAt (hI.mem_nhds (show t ∈ I from ht))
  obtain ⟨P, hi, hP, _⟩ := d2Y g hab hI hq hsub
  let A := coefficient g q P
  let y := fun t => (P t).inverse (J t)
  let v := fun t => (P t).inverse (afs g q J 1 t)
  have hAt (t : ℝ) (ht : t ∈ Icc a b) (u : Qa ℝ (Fin n)) :
      A t u = (P t).inverse (D.curvature (q t) (P t u)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1)) :=
    djQ D P (mem_extChartAt_source _) (hqt t (hsub ht)) u
  have hAc : Qn A (Icc (0 : ℝ) 1) := by
    intro t ht
    exact (cGb D hI hq (hsub (h01 ht))
      (hi t (h01 ht)) (fun u => (hP t (h01 ht) u).1)).continuousAt.continuousWithinAt
  have adR : aWV A 0 1 y v := by
    constructor
    · intro t ht
      exact (bZL g hab (h01 ht) hi
        (hqt t (hsub (h01 ht))) (hP t (h01 ht))
        ((hJ t (hsub (h01 ht))).differentiableAt (by simp))).hasDerivWithinAt
    · intro t ht
      have hDJ := djR g hI hq hJ
        (hsub (h01 ht)) (mem_extChartAt_source _)
      have hd := bZL g hab (h01 ht) hi
        (hqt t (hsub (h01 ht))) (hP t (h01 ht))
        (hDJ.differentiableAt (by simp))
      rw [hjac t ht, map_neg] at hd
      have heq := hAt t (h01 ht) ((P t).inverse (J t))
      rw [(hi t (h01 ht)).self_apply_inverse] at heq
      rw [← heq] at hd
      exact hd.hasDerivWithinAt
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hAc.norm
  let K : ℝ≥0 := ⟨max 1 C, zero_le_one.trans (le_max_left _ _)⟩
  have hK : ∀ t ∈ Icc (0 : ℝ) 1, ‖cym A t‖₊ ≤ K := by
    intro t ht
    exact_mod_cast (jnr A t).trans
      (max_le_max le_rfl (hC ⟨t, ht, rfl⟩))
  have hzero : Poincare.ODE.Linear.bET (cym A) 0 1
      (fun _ => (0 : Qa ℝ (Fin n) × Qa ℝ (Fin n))) := by
    intro t _
    simpa only [map_zero] using hasDerivWithinAt_const t (Icc (0 : ℝ) 1)
      (0 : Qa ℝ (Fin n) × Qa ℝ (Fin n))
  have oC : (y 1, v 1) = 0 := by simp [y, v, hJ1, eKx]
  intro t ht
  have hpair := Poincare.ODE.Linear.bET.jkM hK
    adR.fDd hzero oC ht
  have hy := congrArg (fun z => P t z.1) hpair
  have hv := congrArg (fun z => P t z.2) hpair
  exact ⟨by simpa [y, (hi t (h01 ht)).self_apply_inverse] using hy,
    by simpa [v, (hi t (h01 ht)).self_apply_inverse] using hv⟩
theorem oam
    (D : aO g) {q : ℝ → M} {I : Set ℝ}
    {J : (t : ℝ) → Qc (𝓡 n) (q t)} {a b c : ℝ}
    (ha : a < 0) (hb : 1 < b) (hc : c ∈ Icc (0 : ℝ) 1)
    (hI : IsOpen I) (hq : Qf 𝓘(ℝ, ℝ) (𝓡 n) ∞ q I)
    (hsub : Icc a b ⊆ I)
    (hJ : ∀ t ∈ I, Qh ℝ ∞ (af5 q (q t) J) t)
    (hjac : ∀ t ∈ Icc (0 : ℝ) 1,
      afs g q (afs g q J 1) 1 t =
        -D.curvature (q t) (J t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1))
    (hJ1 : J 1 = 0) (kUo : afs g q J 1 c ≠ 0) :
    afs g q J 1 1 ≠ 0 := by
  intro eKx
  exact kUo (trv D ha hb hI hq hsub hJ hjac hJ1 eKx c hc).2
end PoincareMT.hIy
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold Bundle
namespace PoincareMT.cen
open aOe ah8 abq
open Poincare.ODE.Jacobi
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem trz (D : aO g)
    {q : ℝ → M} {P : ℝ → Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)}
    {t : ℝ} (hi : (P t).IsInvertible)
    (hq : Qp 𝓘(ℝ, ℝ) (𝓡 n) ∞ q t) :
    LinearMap.trace ℝ (Qa ℝ (Fin n)) (coefficient g q P t).toLinearMap =
      D.e4 (q t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1) := by
  obtain ⟨L, hL⟩ := hi
  have heq : coefficient g q P t = D.hI5 (q t) L
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1) := by
    apply ContinuousLinearMap.ext
    intro u
    rw [coefficient, djQ D P (mem_extChartAt_source _) hq]
    simp only [← hL, ContinuousLinearMap.inverse_equiv,
      aO.kUp, ContinuousLinearEquiv.coe_coe]
    rfl
  rw [heq, D.oan]
theorem oao [T2Space M]
    (D : aO g) {q : ℝ → M} {ε C k : ℝ}
    (hε : 0 < ε) (ow : g.og q (Ioo (-ε) (1 + ε)))
    (hC : 0 < C)
    (oM : ∀ t ∈ Icc (0 : ℝ) 1, g.cV (q t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1) = C)
    (hmin : g.edist (q 0) (q 1) = ENNReal.ofReal C)
    (m5 : ∀ t ∈ Icc (0 : ℝ) 1,
      k * C ^ 2 ≤ D.e4 (q t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1)) :
    k * C ^ 2 ≤ 10 * (n : ℝ) := by
  let a := -ε / 2
  let b := 1 + ε / 2
  have ha : a < 0 := by dsimp [a]; linarith
  have hb : 1 < b := by dsimp [b]; linarith
  have hab : a < b := ha.trans (zero_lt_one.trans hb)
  have hsub : Icc a b ⊆ Ioo (-ε) (1 + ε) := by
    intro t ht
    dsimp [a, b] at ht
    constructor <;> linarith [ht.1, ht.2]
  have h01 : Icc (0 : ℝ) 1 ⊆ Ioo a b := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have avn := h01.trans Ioo_subset_Icc_self
  have hq : Qf 𝓘(ℝ, ℝ) (𝓡 n) ∞ q (Ioo (-ε) (1 + ε)) :=
    fun t ht => (Conjugate.Realization.aVh ow ht).contMDiffWithinAt
  have hqt := fun t ht => Conjugate.Realization.aVh ow
    (hsub (show t ∈ Icc a b from ht))
  obtain ⟨P, hi, hP, hp⟩ := d2Y g hab
    isOpen_Ioo hq hsub
  let R := coefficient g q P
  have hRc : Qn R (Icc (0 : ℝ) 1) := by
    intro t ht
    exact (cGb D isOpen_Ioo hq
      (hsub (avn ht)) (hi t (avn ht))
      (fun u => (hP t (avn ht) u).1)).continuousAt.continuousWithinAt
  apply trx hRc
  · intro t ht
    rw [trz D (hi t (avn ht)) (hqt t (avn ht))]
    exact m5 t ht
  · intro i
    let e := EuclideanSpace.basisFun (Fin n) ℝ i
    let W := crU e
    let W' := cZa e
    let V := fun t => P t (W t)
    have hVs : ∀ t ∈ Ioo a b, Qh ℝ ∞ (af5 q (q t) V) t := by
      intro t ht
      exact d2Z (fun u => (hP t (Ioo_subset_Icc_self ht) u).1)
        (kUq e).contDiffAt
    have hleft : V 0 = 0 := by simp [V, W, bbV]
    have hright : V 1 = 0 := by simp [V, W, bbV]
    have hnonneg := Conjugate.Realization.fDa g D
      (V₀ := V) (V₁ := V) (a := 0) (c := 1 / 2) (b := 1)
      (by norm_num) (by norm_num) isOpen_Ioo h01
      (fun t ht => ow t (hsub (Ioo_subset_Icc_self ht)))
      hVs hVs rfl hleft hright hC oM
      (by simpa only [sub_zero, one_mul] using hmin)
    have heq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        aRH.a7s g D q V t =
          a0m R W W' W W' t := by
      rw [e9b D (h01 ht) hi (hqt t (avn ht))
        (hP t (avn ht)) (hp t (avn ht)) (kUq e).contDiffAt]
      simp only [a0m, (oap e t).deriv, W, W', R]
    have hint : IntervalIntegrable (a0m R W W' W W')
        MeasureTheory.volume 0 1 := by
      apply djS <;> rw [uIcc_of_le zero_le_one]
      exacts [hRc, (jns _).continuousOn,
        (jnt _).continuousOn, (jns _).continuousOn,
        (jnt _).continuousOn]
    have d3H : (∫ t in (0 : ℝ)..(1 / 2),
        aRH.a7s g D q V t) =
        ∫ t in (0 : ℝ)..(1 / 2), a0m R W W' W W' t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
      exact heq t ⟨ht.1, by linarith [ht.2]⟩
    have heq₁ : (∫ t in (1 / 2 : ℝ)..1,
        aRH.a7s g D q V t) =
        ∫ t in (1 / 2 : ℝ)..1, a0m R W W' W W' t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at ht
      exact heq t ⟨by linarith [ht.1], ht.2⟩
    rw [d3H, heq₁] at hnonneg
    have hmid : (1 / 2 : ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set (by
        simp only [uIcc_of_le zero_le_one, uIcc_of_le hmid.1]
        exact Icc_subset_Icc_right hmid.2))
      (hint.mono_set (by
        simp only [uIcc_of_le zero_le_one, uIcc_of_le hmid.2]
        exact Icc_subset_Icc_left hmid.1))] at hnonneg
    exact hnonneg
end PoincareMT.cen
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold Bundle
namespace PoincareMT.dOi
open aOe ah8
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {M : Type*} [Qb M] [T2Space M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem ttP
    {q : ℝ → M} {I : Set ℝ} {a b : ℝ}
    (hab : a < b) (hI : IsOpen I) (ow : g.og q I)
    (hsub : Icc a b ⊆ I)
    (P : ℝ → Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3))
    (hi : ∀ t ∈ Icc a b, (P t).IsInvertible)
    (hP : ∀ t ∈ Icc a b, ∀ u,
      Qh ℝ ∞ (af5 q (q t) (fun s => P s u)) t ∧
      afs g q (fun s => P s u) 1 t = 0)
    (hp : ∀ t ∈ Icc a b, ∀ u v,
      g.inner (q t) (P t u) (P t v) = inner ℝ u v)
    (F : M → M) (j6 : q b = F (q a))
    (hF : ∀ u v, g.inner (F (q a))
      (mfderiv (𝓡 3) (𝓡 3) F (q a) u) (mfderiv (𝓡 3) (𝓡 3) F (q a) v) =
      g.inner (q a) u v)
    (aev : mfderiv (𝓡 3) (𝓡 3) F (q a)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) q a 1) = mfderiv 𝓘(ℝ, ℝ) (𝓡 3) q b 1)
    (hne : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) q a 1 ≠ 0)
    (hdet : LinearMap.det (((P b).inverse.comp
      ((mfderiv (𝓡 3) (𝓡 3) F (q a)).comp (P a))).toLinearMap) < 0) :
    ∃ w : Qa ℝ (Fin 3), w ≠ 0 ∧
      P b w = mfderiv (𝓡 3) (𝓡 3) F (q a) (P a w) ∧
      ∀ t ∈ Icc a b,
        Qh ℝ ∞ (af5 q (q t) (fun s => P s w)) t ∧
        afs g q (fun s => P s w) 1 t = 0 ∧
        P t w ≠ 0 ∧
        g.inner (q t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) q t 1) (P t w) = 0 := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  let A := (P b).inverse.comp ((mfderiv (𝓡 3) (𝓡 3) F (q a)).comp (P a))
  have hA : ∀ u v, inner ℝ (A u) (A v) = inner ℝ u v := by
    intro u v
    rw [← hp b hb]
    change g.inner (q b) (P b ((P b).inverse _))
      (P b ((P b).inverse _)) = inner ℝ u v
    rw [(hi b hb).self_apply_inverse, (hi b hb).self_apply_inverse, j6]
    change g.inner (F (q a))
      (mfderiv (𝓡 3) (𝓡 3) F (q a) (P a u))
      (mfderiv (𝓡 3) (𝓡 3) F (q a) (P a v)) = inner ℝ u v
    exact (hF (P a u) (P a v)).trans (hp a ha u v)
  let L := A.toLinearMap.isometryOfInner hA
  let H : Qa ℝ (Fin 3) ≃ₗᵢ[ℝ] Qa ℝ (Fin 3) :=
    LinearIsometryEquiv.ofSurjective L
      (LinearMap.injective_iff_surjective.mp L.injective)
  have kUK : H.toLinearMap.det = -1 := by
    have hn := L.normDet_eq_one
    rw [LinearMap.normDet_eq_abs_det] at hn
    change |A.toLinearMap.det| = 1 at hn
    rw [abs_of_neg hdet] at hn
    change A.toLinearMap.det = -1
    linarith
  let v := (P a).inverse (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) q a 1)
  have hva : P a v = mfderiv 𝓘(ℝ, ℝ) (𝓡 3) q a 1 :=
    (hi a ha).self_apply_inverse _
  have hv : v ≠ 0 := by
    intro hz
    exact hne (by simpa [hz] using hva.symm)
  have hq : Qf 𝓘(ℝ, ℝ) (𝓡 3) ∞ q I :=
    fun t ht => (Conjugate.Realization.aVh ow ht).contMDiffWithinAt
  have hvt : ∀ t ∈ Icc a b, P t v = mfderiv 𝓘(ℝ, ℝ) (𝓡 3) q t 1 :=
    fun t ht => g.jnJ hab hI ow hq hsub hi hP v hva ht
  have hHv : H v = v := by
    change (P b).inverse (mfderiv (𝓡 3) (𝓡 3) F (q a) (P a v)) = v
    rw [hva, aev, ← hvt b hb, (hi b hb).inverse_apply_self]
  obtain ⟨w, hw, hvw, hHw⟩ :=
    ttQ H
      (by simp) kUK hv hHv
  refine ⟨w, hw, ?_, ?_⟩
  · have he := congrArg (P b) hHw
    change P b ((P b).inverse (mfderiv (𝓡 3) (𝓡 3) F (q a) (P a w))) = P b w at he
    rw [(hi b hb).self_apply_inverse] at he
    exact he.symm
  · intro t ht
    refine ⟨(hP t ht w).1, (hP t ht w).2, ?_, ?_⟩
    · exact fun hz => hw ((hi t ht).injective (hz.trans (map_zero (P t)).symm))
    · rw [← hvt t ht, hp t ht, hvw]
end PoincareMT.dOi
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold Bundle
namespace PoincareMT.Conjugate
open aOe ah8 abq cen
open aRH Poincare.ODE.Jacobi
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qb M] [T2Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
set_option maxHeartbeats 1000000 in
theorem txN
    (D : aO g) {q : ℝ → M} {I : Set ℝ}
    {J : (t : ℝ) → Qc (𝓡 n) (q t)} {a b C : ℝ}
    (ha : a < 0) (hb : 1 < b)
    (hI : IsOpen I) (ow : g.og q I) (hsub : Icc a b ⊆ I)
    (hJ : ∀ t ∈ I, Qh ℝ ∞ (af5 q (q t) J) t)
    (hjac : ∀ t ∈ Icc (0 : ℝ) 1,
      afs g q (afs g q J 1) 1 t =
        -D.curvature (q t) (J t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1))
    (hJ0 : J 0 = 0) (hC : 0 < C)
    (oM : ∀ t ∈ Icc (0 : ℝ) 1,
      g.cV (q t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1) = C)
    (hmin : g.edist (q 0) (q 1) = ENNReal.ofReal C)
    (hsec : D.ahW) :
    g.inner (q 1) (afs g q J 1 1) (J 1) ≤
      g.inner (q 1) (J 1) (J 1) := by
  classical
  have hab : a < b := ha.trans (zero_lt_one.trans hb)
  have h01 : Icc (0 : ℝ) 1 ⊆ Ioo a b :=
    fun t ht => ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩
  have avn : Icc (0 : ℝ) 1 ⊆ Icc a b := h01.trans Ioo_subset_Icc_self
  have hq : Qf 𝓘(ℝ, ℝ) (𝓡 n) ∞ q I :=
    fun t ht => (Conjugate.Realization.aVh ow ht).contMDiffWithinAt
  have hqt := fun t ht => hq.contMDiffAt (hI.mem_nhds (show t ∈ I from ht))
  obtain ⟨P, hi, hP, hp⟩ := d2Y g hab hI hq hsub
  let A := coefficient g q P
  let R := fun t => if t ∈ Ioo a b then A t else 0
  let y := fun t => (P t).inverse (J t)
  let v := fun t => (P t).inverse (afs g q J 1 t)
  have hRt (t : ℝ) (ht : t ∈ Ioo a b) : R t = A t := if_pos ht
  have hAt (t : ℝ) (ht : t ∈ Icc a b) (u : Qa ℝ (Fin n)) :
      A t u = (P t).inverse (D.curvature (q t) (P t u)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1)) :=
    djQ D P (mem_extChartAt_source _) (hqt t (hsub ht)) u
  have hRc : Qn R (Icc 0 1) := by
    intro t ht
    have hs := cGb D hI hq (hsub (avn ht))
      (hi t (avn ht)) (fun u => (hP t (avn ht) u).1)
    have heq : R =ᶠ[𝓝 t] A := by
      filter_upwards [isOpen_Ioo.mem_nhds (h01 ht)] with s hs
      exact hRt s hs
    exact (hs.congr_of_eventuallyEq heq).continuousAt.continuousWithinAt
  have hRs : ∀ t, ∀ u w : Qa ℝ (Fin n),
      inner ℝ (R t u) w = inner ℝ u (R t w) := by
    intro t u w
    by_cases ht : t ∈ Ioo a b
    · have ht' := Ioo_subset_Icc_self ht
      rw [hRt t ht, ← hp t ht', ← hp t ht', hAt t ht', hAt t ht',
        (hi t ht').self_apply_inverse, (hi t ht').self_apply_inverse]
      exact g7t D _ _ _ _
    · simp only [R, if_neg ht, zero_apply, inner_zero_left, inner_zero_right]
  have hRn : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u : Qa ℝ (Fin n),
      0 ≤ inner ℝ (R t u) u := by
    intro t ht u
    rw [hRt t (h01 ht), ← hp t (avn ht), hAt t (avn ht),
      (hi t (avn ht)).self_apply_inverse]
    exact hsec (q t) (P t u) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1)
  have hyd (t : ℝ) (ht : t ∈ Icc a b) : Ql y (v t) t :=
    bZL g hab ht hi (hqt t (hsub ht))
      (hP t ht) ((hJ t (hsub ht)).differentiableAt (by simp))
  have hys : Qw ℝ ∞ y (Ioo a b) := by
    intro t ht
    exact (emX (hi t (Ioo_subset_Icc_self ht))
      (hqt t (hsub (Ioo_subset_Icc_self ht)))
      (fun u => (hP t (Ioo_subset_Icc_self ht) u).1)
      (hJ t (hsub (Ioo_subset_Icc_self ht)))).contDiffWithinAt
  have adR : aWV R 0 1 y v := by
    constructor
    · exact fun t ht => (hyd t (avn ht)).hasDerivWithinAt
    · intro t ht
      have hDJ := djR g hI hq hJ
        (hsub (avn ht)) (mem_extChartAt_source _)
      have hd := bZL g hab (avn ht) hi
        (hqt t (hsub (avn ht))) (hP t (avn ht))
        (hDJ.differentiableAt (by simp))
      rw [hjac t ht, map_neg] at hd
      have heq := hAt t (avn ht) ((P t).inverse (J t))
      rw [(hi t (avn ht)).self_apply_inverse] at heq
      rw [← heq, ← hRt t (h01 ht)] at hd
      exact hd.hasDerivWithinAt
  have hy0 : y 0 = 0 := by simp [y, hJ0]
  let W : ℝ → Qa ℝ (Fin n) := y - fun t => t • y 1
  let W' : ℝ → Qa ℝ (Fin n) := v - fun _ => y 1
  let V : ℝ → Qa ℝ (Fin n) := fun t => P t (W t)
  have hWs : Qw ℝ ∞ W (Ioo a b) :=
    hys.sub ((contDiff_id.smul contDiff_const).contDiffOn)
  have hWd (t : ℝ) (ht : t ∈ Icc a b) : deriv W t = W' t := by
    simpa only [W, W', Pi.sub_apply, id_eq, one_smul] using
      ((hyd t ht).sub ((hasDerivAt_id t).smul_const (y 1))).deriv
  have hVs : ∀ t ∈ Ioo a b, Qh ℝ ∞ (af5 q (q t) V) t := by
    intro t ht
    exact d2Z (fun u => (hP t (Ioo_subset_Icc_self ht) u).1)
      (hWs.contDiffAt (isOpen_Ioo.mem_nhds ht))
  have hindex := Realization.fDa g D
    (a := 0) (c := 1 / 2) (b := 1) (by norm_num) (by norm_num)
    isOpen_Ioo h01 (fun t ht => ow t (hsub (Ioo_subset_Icc_self ht)))
    hVs hVs rfl (by simp [V, W, hy0]) (by simp [V, W]) hC oM
    (by simpa only [sub_zero, one_mul] using hmin)
  have heq (t : ℝ) (ht : t ∈ Icc 0 1) :
      a7s g D q V t = a0m R W W' W W' t := by
    rw [e9b D (h01 ht) hi (hqt t (hsub (avn ht)))
      (hP t (avn ht)) (hp t (avn ht))
      (hWs.contDiffAt (isOpen_Ioo.mem_nhds (h01 ht)))]
    simp only [a0m, hWd t (avn ht), hRt t (h01 ht), A]
  have hWc : Qn W (Icc 0 1) := hWs.continuousOn.mono h01
  have d20 : Qn W' (Icc 0 1) := adR.continuousOn_snd.sub continuousOn_const
  have hIc : Qn (a7s g D q V) (Icc 0 1) :=
    (g7u hRc hWc d20 hWc d20).congr
      (fun t ht => heq t ht)
  have hIi : IntervalIntegrable (a7s g D q V) volume 0 1 :=
    hIc.intervalIntegrable_of_Icc zero_le_one
  have bRV : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have bHG : (1 / 2 : ℝ) ≤ 1 := by norm_num
  rw [intervalIntegral.integral_add_adjacent_intervals
    (hIi.mono_set (by
      simpa only [uIcc_of_le bRV, uIcc_of_le zero_le_one] using
        Icc_subset_Icc le_rfl bHG))
    (hIi.mono_set (by
      simpa only [uIcc_of_le bHG, uIcc_of_le zero_le_one] using
        Icc_subset_Icc bRV le_rfl))] at hindex
  have hidx : 0 ≤ aXM R 0 1 W W' W W' := by
    convert hindex using 1
    exact intervalIntegral.integral_congr fun t ht =>
      (heq t (by simpa only [uIcc_of_le zero_le_one] using ht)).symm
  have hbound := adR.txO hRc hRs hRn hy0 hidx
  have ht1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hvP : P 1 (v 1) = afs g q J 1 1 := by
    simp only [v]
    exact (hi 1 (avn ht1)).self_apply_inverse _
  have hyP : P 1 (y 1) = J 1 := by
    simp only [y]
    exact (hi 1 (avn ht1)).self_apply_inverse _
  calc
    g.inner (q 1) (afs g q J 1 1) (J 1) =
        inner ℝ (v 1) (y 1) := by rw [← hvP, ← hyP, hp 1 (avn ht1)]
    _ ≤ inner ℝ (y 1) (y 1) := hbound
    _ = g.inner (q 1) (J 1) (J 1) := by rw [← hyP, hp 1 (avn ht1)]
end PoincareMT.Conjugate
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold Bundle
namespace PoincareMT.cen
open aOe ah8 abq
open Poincare.ODE.Jacobi
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
set_option maxHeartbeats 1000000 in
theorem twd
    (D : aO g) {q : ℝ → M} {I : Set ℝ}
    {J : (t : ℝ) → Qc (𝓡 n) (q t)} {a b c : ℝ}
    (ha : a < 0) (hb : 1 < b) (hc : c ∈ Ioo (0 : ℝ) 1)
    (hI : IsOpen I) (hq : Qf 𝓘(ℝ, ℝ) (𝓡 n) ∞ q I)
    (hsub : Icc a b ⊆ I)
    (hJ : ∀ t ∈ I, Qh ℝ ∞ (af5 q (q t) J) t)
    (hjac : ∀ t ∈ Icc (0 : ℝ) 1,
      afs g q (afs g q J 1) 1 t =
        -D.curvature (q t) (J t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1))
    (hJ0 : J 0 = 0) (hJc : J c = 0)
    (hMh : afs g q J 1 0 ≠ 0) :
    ∃ V₀ V₁ : (t : ℝ) → Qc (𝓡 n) (q t),
      (∀ t ∈ Ioo a b, Qh ℝ ∞ (af5 q (q t) V₀) t) ∧
      (∀ t ∈ Ioo a b, Qh ℝ ∞ (af5 q (q t) V₁) t) ∧
      V₀ 0 = 0 ∧ V₁ 1 = 0 ∧ V₀ c = V₁ c ∧
      (∫ t in (0 : ℝ)..c, aRH.a7s g D q V₀ t) +
        (∫ t in c..1, aRH.a7s g D q V₁ t) < 0 := by
  classical
  have hab : a < b := ha.trans (zero_lt_one.trans hb)
  have h01 : Icc (0 : ℝ) 1 ⊆ Ioo a b :=
    fun t ht => ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩
  have avn : Icc (0 : ℝ) 1 ⊆ Icc a b := h01.trans Ioo_subset_Icc_self
  have hqt := fun t ht => hq.contMDiffAt (hI.mem_nhds (show t ∈ I from ht))
  obtain ⟨P, hi, hP, hp⟩ := d2Y g hab hI hq hsub
  let A := coefficient g q P
  let R := fun t => if t ∈ Ioo a b then A t else 0
  let y := fun t => (P t).inverse (J t)
  let v := fun t => (P t).inverse (afs g q J 1 t)
  have hRt (t : ℝ) (ht : t ∈ Ioo a b) : R t = A t := if_pos ht
  have hAt (t : ℝ) (ht : t ∈ Icc a b) (u : Qa ℝ (Fin n)) :
      A t u = (P t).inverse (D.curvature (q t) (P t u)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1)) :=
    djQ D P (mem_extChartAt_source _) (hqt t (hsub ht)) u
  have hRc : Qw ℝ ∞ R (Ioo a b) := by
    intro t ht
    have hs := cGb D hI hq (hsub (Ioo_subset_Icc_self ht))
      (hi t (Ioo_subset_Icc_self ht)) (fun u => (hP t (Ioo_subset_Icc_self ht) u).1)
    have heq : R =ᶠ[𝓝 t] A := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact hRt s hs
    exact (hs.congr_of_eventuallyEq heq).contDiffWithinAt
  have hRs : ∀ t, ∀ u w : Qa ℝ (Fin n),
      inner ℝ (R t u) w = inner ℝ u (R t w) := by
    intro t u w
    by_cases ht : t ∈ Ioo a b
    · have ht' := Ioo_subset_Icc_self ht
      rw [hRt t ht, ← hp t ht', ← hp t ht', hAt t ht', hAt t ht',
        (hi t ht').self_apply_inverse, (hi t ht').self_apply_inverse]
      exact g7t D _ _ _ _
    · simp only [R, if_neg ht, zero_apply, inner_zero_left, inner_zero_right]
  have hyd (t : ℝ) (ht : t ∈ Icc a b) : Ql y (v t) t :=
    bZL g hab ht hi (hqt t (hsub ht))
      (hP t ht) ((hJ t (hsub ht)).differentiableAt (by simp))
  have hys : Qw ℝ ∞ y (Ioo a b) := by
    intro t ht
    exact (emX (hi t (Ioo_subset_Icc_self ht))
      (hqt t (hsub (Ioo_subset_Icc_self ht)))
      (fun u => (hP t (Ioo_subset_Icc_self ht) u).1)
      (hJ t (hsub (Ioo_subset_Icc_self ht)))).contDiffWithinAt
  have adR : aWV R 0 1 y v := by
    constructor
    · exact fun t ht => (hyd t (avn ht)).hasDerivWithinAt
    · intro t ht
      have hDJ := djR g hI hq hJ
        (hsub (avn ht)) (mem_extChartAt_source _)
      have hd := bZL g hab (avn ht) hi
        (hqt t (hsub (avn ht))) (hP t (avn ht))
        (hDJ.differentiableAt (by simp))
      rw [hjac t ht, map_neg] at hd
      have heq := hAt t (avn ht) ((P t).inverse (J t))
      rw [(hi t (avn ht)).self_apply_inverse] at heq
      rw [← heq, ← hRt t (h01 ht)] at hd
      exact hd.hasDerivWithinAt
  have hy0 : y 0 = 0 := by simp [y, hJ0]
  have hyc : y c = 0 := by simp [y, hJc]
  have hyne : ∃ t ∈ Icc (0 : ℝ) 1, y t ≠ 0 := by
    by_contra h
    push Not at h
    have hzero : HasDerivWithinAt y (0 : Qa ℝ (Fin n)) (Icc 0 1) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Icc 0 1) (0 : Qa ℝ (Fin n))).congr
        (fun t ht => h t ht) hy0
    have hv0 : v 0 = 0 :=
      ((adR.djT 0 ⟨le_rfl, zero_le_one⟩).derivWithin
        (uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩)).symm.trans
      (hzero.derivWithin (uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩))
    apply hMh
    have txm := congrArg (P 0) hv0
    simpa only [v, (hi 0 (avn ⟨le_rfl, zero_le_one⟩)).self_apply_inverse,
      map_zero] using txm
  obtain ⟨s, hs⟩ := adR.txk hc (hRc.continuousOn.mono h01) hRs hy0 hyc hyne
  let Z := crU (v c)
  let DZ := cZa (v c)
  let W₀ := y + s • Z
  let W₁ := s • Z
  have hZd : ∀ t, Ql Z (DZ t) t := oap (v c)
  have hZs : Qg ℝ ∞ Z := kUq (v c)
  have och : Qw ℝ ∞ W₀ (Ioo a b) :=
    hys.add (hZs.const_smul s).contDiffOn
  have hMY : Qg ℝ ∞ W₁ := hZs.const_smul s
  have jn8 (t : ℝ) (ht : t ∈ Icc a b) :
      deriv W₀ t = (v + s • DZ) t := by
    simpa only [Pi.add_apply, Pi.smul_apply] using
      ((hyd t ht).add ((hZd t).const_smul s)).deriv
  have txn (t : ℝ) : deriv W₁ t = (s • DZ) t := by
    simpa only [Pi.smul_apply] using ((hZd t).const_smul s).deriv
  let V₀ : (t : ℝ) → Qc (𝓡 n) (q t) := fun t => P t (W₀ t)
  let V₁ : (t : ℝ) → Qc (𝓡 n) (q t) := fun t => P t (W₁ t)
  have txo : ∀ t ∈ Ioo a b, Qh ℝ ∞ (af5 q (q t) V₀) t := by
    intro t ht
    exact d2Z (fun u => (hP t (Ioo_subset_Icc_self ht) u).1)
      (och.contDiffAt (isOpen_Ioo.mem_nhds ht))
  have hA6 : ∀ t ∈ Ioo a b, Qh ℝ ∞ (af5 q (q t) V₁) t := by
    intro t ht
    exact d2Z (fun u => (hP t (Ioo_subset_Icc_self ht) u).1)
      hMY.contDiffAt
  refine ⟨V₀, V₁, txo, hA6, ?_, ?_, ?_, ?_⟩
  · simp [V₀, W₀, Z, crU, bbV, hy0]
  · simp [V₁, W₁, Z, crU, bbV]
  · simp [V₀, V₁, W₀, W₁, hyc]
  · have e₀ : (∫ t in (0 : ℝ)..c,
        aRH.a7s g D q V₀ t) =
        aXM R 0 c W₀ (v + s • DZ) W₀ (v + s • DZ) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hc.1.le] at ht
      have biM : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hc.2.le⟩
      rw [e9b D (h01 biM) hi
        (hqt t (hsub (avn biM))) (hP t (avn biM)) (hp t (avn biM))
        (och.contDiffAt (isOpen_Ioo.mem_nhds (h01 biM)))]
      simp only [a0m, jn8 t (avn biM), hRt t (h01 biM), A]
    have e₁ : (∫ t in c..(1 : ℝ),
        aRH.a7s g D q V₁ t) =
        aXM R c 1 W₁ (s • DZ) W₁ (s • DZ) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hc.2.le] at ht
      have biM : t ∈ Icc (0 : ℝ) 1 := ⟨hc.1.le.trans ht.1, ht.2⟩
      rw [e9b D (h01 biM) hi
        (hqt t (hsub (avn biM))) (hP t (avn biM)) (hp t (avn biM))
        hMY.contDiffAt]
      simp only [a0m, txn t, hRt t (h01 biM), A]
    rw [e₀, e₁]
    exact hs
end PoincareMT.cen
end
end
section
noncomputable section
open Set Function MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M]
  [Qk M] [Qq M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem tuG
    (g : RiemannianMetric n M) (D : aO g)
    (hc : mC g) (p : M) {K C r : ℝ}
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hr1 : r ≤ 1)
    (hrK : r ≤ Poincare.ODE.Jacobi.a5b K)
    (hrρ : r ≤ g.aVj hc C p)
    (kq : ∀ x : M, D.iQ x ≤ K) :
    ENNReal.ofReal (((n.factorial : ℝ) * (2 : ℝ) ^ n)⁻¹) *
        volume (Metric.ball (0 : Qa ℝ (Fin n)) r) ≤
      g.e6 (g.ball p 1) := by
  have hcompact := g.aEl hc p 1
  have hclosure : Qi (closure (g.ball p 1)) :=
    hcompact.of_isClosed_subset isClosed_closure
      (closure_minimal (fun x hx => show g.edist p x ≤ ENNReal.ofReal 1 from hx.le)
        hcompact.isClosed)
  obtain ⟨L, e, hL, he, he0, hed, ow, hb⟩ :=
    g.kUs D p
      (by norm_num : (0 : ℝ) < 1) hK hclosure (fun x _ => kq x)
  have hsub : Metric.ball (0 : Qa ℝ (Fin n)) r ⊆ Metric.ball 0 1 :=
    Metric.ball_subset_ball hr1
  apply g.tuH p (he.mono hsub)
    (g.obb hc p
      (by norm_num : (0 : ℝ) < 1) hC hr1 hrρ L e hL he0 hed
      (fun v hv => (ow v hv).1))
  · intro v hv
    have hdist := ((ow v (hsub hv)).2 1 (by norm_num)).2
    simp only [one_smul, ENNReal.ofReal_one, mul_one] at hdist
    exact hdist.trans_lt (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1) |>.mpr
      ((show ‖v‖ < r by simpa using hv).trans_le hr1))
  · intro v hv w
    exact (hb v (hsub hv) ((show ‖v‖ < r by simpa using hv).le.trans hrK)).2 w |>.1
theorem tuI
    (g : RiemannianMetric n M) (D : aO g)
    (hc : mC g) {K C ρ : ℝ}
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hρ : 0 < ρ)
    (hsec : ∀ x (u v : Qc (𝓡 n) x), |D.oH x u v| ≤ K)
    (hinj : ∀ x : M, ρ ≤ g.aVj hc C x) :
    ∃ v : ℝ, 0 < v ∧ ∀ x : M,
      ENNReal.ofReal v ≤ g.e6 (g.ball x 1) := by
  let K' := 4 * (n : ℝ) ^ 2 * K
  have hK' : 0 ≤ K' := by dsimp [K']; positivity
  let r := min 1 (min ρ (Poincare.ODE.Jacobi.a5b K'))
  have hr : 0 < r := lt_min zero_lt_one
    (lt_min hρ (Poincare.ODE.Jacobi.eKy K'))
  let v : ℝ≥0∞ := ENNReal.ofReal (((n.factorial : ℝ) * (2 : ℝ) ^ n)⁻¹) *
    volume (Metric.ball (0 : Qa ℝ (Fin n)) r)
  have alA : 0 < v := by
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      (Metric.measure_ball_pos volume _ hr).ne'
  have obt : v ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne
  refine ⟨v.toReal, ENNReal.toReal_pos alA.ne' obt, ?_⟩
  intro p
  rw [ENNReal.ofReal_toReal obt]
  exact g.tuG D hc p
    hK' hC (min_le_left _ _)
    ((min_le_right _ _).trans (min_le_right _ _))
    (((min_le_right _ _).trans (min_le_left _ _)).trans (hinj p))
    (fun x => D.kO2 x hK (hsec x))
end PoincareMT.RiemannianMetric
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set Filter
open scoped ENNReal Manifold ContDiff Topology
namespace Poincare.aCt
variable {n : ℕ} {M : Type*} [Qb M] [T2Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem fb8
    (g : PoincareMT.RiemannianMetric n M) (p : M) {R : ℝ}
    (hR : 0 < R) (hcompact : Qi (closure (g.ball p R)))
    (L : Qa ℝ (Fin n) ≃L[ℝ] Qa ℝ (Fin n))
    (e : Qa ℝ (Fin n) → M)
    (hL : ∀ v w, g.c7 (extChartAt (𝓡 n) p).symm
      (extChartAt (𝓡 n) p p) (L v) (L w) = inner ℝ v w)
    (he0 : e 0 = p)
    (hed : Qv (fun v => extChartAt (𝓡 n) p (e v))
      L.toContinuousLinearMap 0)
    (ow : ∀ v ∈ Metric.ball 0 R,
      g.og (fun t : ℝ => e (t • v))
        {t : ℝ | t • v ∈ Metric.ball 0 R}) :
    e '' aC2 (fun v => g.edist p (e v)) R = g.ball p R := by
  apply Set.Subset.antisymm
  · rintro q ⟨v, hv, rfl⟩
    change g.edist p (e v) < ENNReal.ofReal R
    have hMe : g.edist p (e v) = ENNReal.ofReal ‖v‖ := hv.2
    rw [hMe]
    exact (ENNReal.ofReal_lt_ofReal_iff hR).mpr
      (by simpa only [Metric.mem_ball, dist_zero_right] using hv.1)
  · intro q hq
    obtain ⟨ε, hε, γ, hγ, hγ0, hγ1, hmin⟩ :=
      g.cro p q hR hcompact hq
    let c := extChartAt (𝓡 n) p
    let w := deriv (fun t => c (γ t)) 0
    let v := L.symm w
    have h0 : (0 : ℝ) ∈ Ioo (-ε) (1 + ε) := by constructor <;> linarith
    have hγw : Ql (fun t => c (γ t)) w 0 :=
      (hγ.aQV h0 p
        (by simpa only [hγ0] using mem_extChartAt_source p)).1
    have oM : ENNReal.ofReal (g.cV p w) = g.edist p q :=
      hγ.bxn hε hγ0 hγw hmin
    have hLv : L v = w := L.apply_symm_apply w
    have hnorm : g.cV p w = ‖v‖ := by
      rw [← hLv]
      unfold PoincareMT.RiemannianMetric.cV
      rw [← g.bHH p (L v) (L v), hL,
        real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg v)]
    rw [hnorm] at oM
    have hv : v ∈ Metric.ball 0 R := by
      rw [Metric.mem_ball, dist_zero_right]
      exact (ENNReal.ofReal_lt_ofReal_iff hR).mp (oM.trans_lt hq)
    have hη : g.og (fun t : ℝ => e (t • v)) (Icc (0 : ℝ) 1) := by
      intro t ht
      apply ow v hv t
      change t • v ∈ Metric.ball 0 R
      rw [Metric.mem_ball, dist_zero_right] at hv ⊢
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg v)).trans_lt (by simpa using hv)
    have hηw : Ql (fun t : ℝ => c (e (t • v))) w 0 := by
      have dyS : Ql (fun t : ℝ => t • v) v 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
      have hcomp := hed.comp_hasDerivAt_of_eq 0 dyS (by simp)
      simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe, hLv] using hcomp
    have hγ' : g.og γ (Icc (0 : ℝ) 1) := by
      intro t ht
      exact hγ t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have heq : e v = q := by
      have hh := PoincareMT.RiemannianMetric.eKp
        hγ' hη hγ0 (by simpa using he0) hγw hηw
      simpa only [one_smul, hγ1] using hh.symm
    refine ⟨v, ⟨hv, ?_⟩, heq⟩
    change g.edist p (e v) = ENNReal.ofReal ‖v‖
    simpa only [heq] using oM.symm
omit [T2Space M] in
theorem jny
    (g : PoincareMT.RiemannianMetric n M) (p : M)
    {e : Qa ℝ (Fin n) → M} {R r : ℝ}
    (hcover : e '' aC2 (fun v => g.edist p (e v)) R = g.ball p R)
    (hr : 0 < r) (hrR : r ≤ R) :
    e '' (aC2 (fun v => g.edist p (e v)) R ∩ Metric.ball 0 r) =
      g.ball p r := by
  apply Set.Subset.antisymm
  · rintro q ⟨v, ⟨hv, hvr⟩, rfl⟩
    have hMe : g.edist p (e v) = ENNReal.ofReal ‖v‖ := hv.2
    change g.edist p (e v) < ENNReal.ofReal r
    rw [hMe]
    exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr
      (by simpa only [Metric.mem_ball, dist_zero_right] using hvr)
  · intro q hq
    have hqR : q ∈ g.ball p R := hq.trans_le (ENNReal.ofReal_le_ofReal hrR)
    rw [← hcover] at hqR
    obtain ⟨v, hv, rfl⟩ := hqR
    refine ⟨v, ⟨hv, ?_⟩, rfl⟩
    have hMe : g.edist p (e v) = ENNReal.ofReal ‖v‖ := hv.2
    change g.edist p (e v) < ENNReal.ofReal r at hq
    rw [hMe] at hq
    simpa only [Metric.mem_ball, dist_zero_right] using
      (ENNReal.ofReal_lt_ofReal_iff hr).mp hq
end Poincare.aCt
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal Bundle
namespace Poincare.aCt
variable {n : ℕ} {M : Type*} [Qb M] [T2Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem tvy
    (g : PoincareMT.RiemannianMetric n M) (p : M) {R : ℝ}
    {L : Qa ℝ (Fin n) ≃L[ℝ] Qa ℝ (Fin n)}
    {e : Qa ℝ (Fin n) → M}
    (he0 : e 0 = p)
    (hed : Qv (fun v => extChartAt (𝓡 n) p (e v))
      L.toContinuousLinearMap 0)
    (ow : ∀ v ∈ Metric.ball 0 R,
      g.og (fun t : ℝ => e (t • v))
        {t : ℝ | t • v ∈ Metric.ball 0 R})
    (oM : ∀ v ∈ Metric.ball 0 R,
      g.cV (e ((0 : ℝ) • v))
        (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) (fun t : ℝ => e (t • v)) 0 1) = ‖v‖) :
    InjOn e (aC2 (fun v => g.edist p (e v)) R \
      aVz (aC2 (fun v => g.edist p (e v)) R) R) := by
  intro v hv w hw heq
  have hnorm : ‖v‖ = ‖w‖ := by
    have hh := hv.1.2.symm.trans ((congrArg (g.edist p) heq).trans hw.1.2)
    have hreal := congrArg ENNReal.toReal hh
    simpa only [ENNReal.toReal_ofReal (norm_nonneg v),
      ENNReal.toReal_ofReal (norm_nonneg w)] using hreal
  by_cases hv0 : v = 0
  · have hw0 : w = 0 := norm_eq_zero.mp (by simpa only [hv0, norm_zero] using hnorm.symm)
    exact hv0.trans hw0.symm
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  obtain ⟨q, hq, hqR, hqS⟩ : ∃ q : ℚ, 1 < (q : ℝ) ∧ (q : ℝ) * ‖v‖ < R ∧
      (q : ℝ) • v ∈ aC2 (fun z => g.edist p (e z)) R := by
    by_contra h
    apply hv.2
    refine ⟨hv.1, hv0, mem_iInter.mpr ?_⟩
    intro q hq
    exact h ⟨q, hq⟩
  have acW {z : Qa ℝ (Fin n)} {b : ℝ} (hb : b * ‖z‖ < R)
      {t : ℝ} (ht : t ∈ Icc (0 : ℝ) b) : t • z ∈ Metric.ball 0 R := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg z)).trans_lt hb
  have hγ : g.og (fun t : ℝ => e (t • v)) (Icc (0 : ℝ) (q : ℝ)) :=
    fun t ht => ow v hv.1.1 t (acW hqR ht)
  have hwR : (1 : ℝ) * ‖w‖ < R := by
    simpa only [one_mul, Metric.mem_ball, dist_zero_right] using hw.1.1
  have hη : g.og (fun t : ℝ => e (t • w)) (Icc (0 : ℝ) 1) :=
    fun t ht => ow w hw.1.1 t (acW hwR ht)
  have bRT : ∀ t ∈ Icc (0 : ℝ) (q : ℝ),
      g.cV (e (t • v))
        (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) (fun t : ℝ => e (t • v)) t 1) = ‖v‖ := by
    intro t ht
    have h := enu g hγ ht (show (0 : ℝ) ∈ Icc 0 (q : ℝ) by
      constructor <;> linarith)
    exact h.trans (oM v hv.1.1)
  have gqu : ∀ t ∈ Icc (0 : ℝ) 1,
      g.cV (e (t • w))
        (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) (fun t : ℝ => e (t • w)) t 1) = ‖v‖ := by
    intro t ht
    have h := enu g hη ht (by simp : (0 : ℝ) ∈ Icc 0 1)
    exact h.trans ((oM w hw.1.1).trans hnorm.symm)
  have hdist : g.edist (e ((0 : ℝ) • v)) (e ((q : ℝ) • v)) =
      ENNReal.ofReal ((q : ℝ) * ‖v‖) := by
    simpa only [mem_ofPred_eq, zero_smul, he0, norm_smul,
      Real.norm_of_nonneg (by linarith : 0 ≤ (q : ℝ))]
      using hqS.2
  have iJ := tvz g hq hpos hγ hη
    (by simp) (by simpa only [one_smul] using heq) bRT gqu hdist
    0 (by simp)
  have hderiv (z : Qa ℝ (Fin n)) :
      Ql (fun t : ℝ => extChartAt (𝓡 n) p (e (t • z))) (L z) 0 := by
    have dyS : Ql (fun t : ℝ => t • z) z 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const z
    simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe] using
      hed.comp_hasDerivAt_of_eq 0 dyS (by simp)
  apply L.injective
  have hd := (iJ.fun_comp (extChartAt (𝓡 n) p)).deriv_eq
  change deriv (fun t : ℝ => extChartAt (𝓡 n) p (e (t • v))) 0 =
    deriv (fun t : ℝ => extChartAt (𝓡 n) p (e (t • w))) 0 at hd
  simpa only [(hderiv v).deriv, (hderiv w).deriv] using hd
end Poincare.aCt
end
end
section
noncomputable section
set_option maxHeartbeats 1000000
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {m : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin (m + 1))) M] [Qe (𝓡 (m + 1)) ∞ M]
theorem tu5
    (g : RiemannianMetric (m + 1) M) (D : aO g) (hm : 0 < m)
    {e : Qa ℝ (Fin (m + 1)) → M}
    {U : Set (Qa ℝ (Fin (m + 1)))}
    (hU : IsOpen U) (h0 : (0 : Qa ℝ (Fin (m + 1))) ∈ U)
    (he : Qf (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ e U)
    (ow : ∀ v ∈ U, g.og (fun s : ℝ => e (s • v)) {s | s • v ∈ U})
    (d7 : ∀ u v : Qa ℝ (Fin (m + 1)),
      g.inner (e 0) (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e 0 u)
        (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e 0 v) = inner ℝ u v)
    (θ : Qa ℝ (Fin (m + 1))) (hθ : ‖θ‖ = 1)
    {b t κ : ℝ} (hb : 0 < b) (hsub : ∀ s ∈ Icc 0 b, s • θ ∈ U)
    (ht : t ∈ Ioo 0 b)
    (hi : Function.Injective (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e (t • θ)))
    (m5 : ∀ v : Qc (𝓡 (m + 1)) (e (t • θ)),
      -(m : ℝ) * κ * g.inner (e (t • θ)) v v ≤ D.e4 (e (t • θ)) v v) :
    deriv (deriv (fun s : ℝ =>
      s * g.zR e (s • θ) ^ (1 / (m : ℝ)))) t ≤
      κ * (t * g.zR e (t • θ) ^ (1 / (m : ℝ))) := by
  obtain ⟨basis, tvh⟩ := jnQ θ hθ
  subst θ
  obtain ⟨P, hP0, hPi, hpair, hrad, hJ0, hJ, hV⟩ :=
    g.kUV D hU h0 he ow d7 (basis 0) hb hsub
  let J : ℝ → Qa ℝ (Fin (m + 1)) →L[ℝ] Qa ℝ (Fin (m + 1)) :=
    fun s => (P s).inverse.comp (s • mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e (s • basis 0))
  let K : ℝ → Qa ℝ (Fin (m + 1)) →L[ℝ] Qa ℝ (Fin (m + 1)) :=
    fun s => (P s).inverse.comp
      ((g.ckV (e (s • basis 0)) (P s (basis 0))).comp (P s))
  have hK (s : ℝ) (hs : s ∈ Icc 0 b) : LinearMap.IsSymmetric (K s).toLinearMap := by
    intro u v
    change inner ℝ ((P s).inverse (g.ckV (e (s • basis 0))
      (P s (basis 0)) (P s u))) v =
        inner ℝ u ((P s).inverse (g.ckV (e (s • basis 0))
          (P s (basis 0)) (P s v)))
    rw [← hpair s hs, ← hpair s hs, (hPi s hs).self_apply_inverse,
      (hPi s hs).self_apply_inverse, g.eKL D,
      g.eKL D]
    exact D.kUW _ _ _ _
  have hKr (s : ℝ) (_hs : s ∈ Icc 0 b) : K s (basis 0) = 0 := by
    change (P s).inverse (g.ckV (e (s • basis 0))
      (P s (basis 0)) (P s (basis 0))) = 0
    rw [g.obG D, map_zero]
  have hdet (s : ℝ) (hs : s ∈ Icc 0 b) (hs0 : 0 < s) :
      |((LinearMap.toMatrix basis.toBasis basis.toBasis (J s).toLinearMap).submatrix
        Fin.succ Fin.succ).det| = s ^ m * g.zR e (s • basis 0) :=
    g.kUX e basis hs0
      (P s) (hPi s hs) (hpair s hs) (hrad s hs).symm
  have ht' : t ∈ Icc 0 b := ⟨ht.1.le, ht.2.le⟩
  have hρ := (g.aFq
    (he.contMDiffAt (hU.mem_nhds (hsub t ht'))) hi).2
  have hne : ((LinearMap.toMatrix basis.toBasis basis.toBasis (J t).toLinearMap).submatrix
      Fin.succ Fin.succ).det ≠ 0 := by
    apply abs_pos.mp
    rw [hdet t ht' ht.1]
    exact mul_pos (pow_pos ht.1 _) hρ
  have htrace : -(m : ℝ) * κ ≤
      ((LinearMap.toMatrix basis.toBasis basis.toBasis (K t).toLinearMap).submatrix
        Fin.succ Fin.succ).trace := by
    have htr : ((LinearMap.toMatrix basis.toBasis basis.toBasis
        (K t).toLinearMap).submatrix Fin.succ Fin.succ).trace =
        D.e4 (e (t • basis 0)) (P t (basis 0)) (P t (basis 0)) :=
      g.obH
        D (e (t • basis 0)) basis (P t) (hPi t ht') (hpair t ht')
    rw [htr]
    have h := m5 (P t (basis 0))
    rw [hpair t ht', basis.inner_eq_ite, if_pos rfl, mul_one] at h
    exact h
  have hcomp := obE basis
    (J := J) (V := deriv J) (K := K) hm
    (fun s hs => ((hJ s hs).differentiableAt (by simp)).hasDerivAt)
    hV hK hKr hJ0 ht hne htrace
  have heq : (fun s =>
      |((LinearMap.toMatrix basis.toBasis basis.toBasis (J s).toLinearMap).submatrix
        Fin.succ Fin.succ).det| ^ (1 / (m : ℝ))) =ᶠ[𝓝 t]
      (fun s => s * g.zR e (s • basis 0) ^ (1 / (m : ℝ))) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    have hρ0 : 0 ≤ g.zR e (s • basis 0) := Real.sqrt_nonneg _
    rw [hdet s ⟨hs.1.le, hs.2.le⟩ hs.1,
      Real.mul_rpow (pow_nonneg hs.1.le _) hρ0, one_div,
      Real.pow_rpow_inv_natCast hs.1.le hm.ne']
  rw [heq.deriv.deriv_eq] at hcomp
  have hval : |((LinearMap.toMatrix basis.toBasis basis.toBasis
      (J t).toLinearMap).submatrix Fin.succ Fin.succ).det| ^ (1 / (m : ℝ)) =
      t * g.zR e (t • basis 0) ^ (1 / (m : ℝ)) := heq.self_of_nhds
  exact hcomp.trans_eq (congrArg (κ * ·) hval)
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
set_option maxHeartbeats 800000
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.abq
open ah8 Poincare.Riemannian.aVo
variable {E : Type*} [Qj E] [Qs ℝ E]
local instance : Qj (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : Qs ℝ (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace
local instance : Qj (E →L[ℝ] E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : Qs ℝ (E →L[ℝ] E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace
local instance : Qj (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : Qs ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace
private theorem goj (z d : ℝ × E) :
    fderiv ℝ (fun p : ℝ × E => p.1 • p.2) z d = z.1 • d.2 + d.1 • z.2 := by
  rw [fderiv_fun_smul differentiableAt_fst differentiableAt_snd]
  rw [hasFDerivAt_fst.fderiv, hasFDerivAt_snd.fderiv]
  rfl
def dx9 (T : E → E →L[ℝ] E) (z : ℝ × E) : E →L[ℝ] E :=
  z.1 • (T (z.1 • z.2)).inverse
def eom (Γ : E → E →L[ℝ] E →L[ℝ] E)
    (T : E → E →L[ℝ] E) (z : ℝ × E) : E →L[ℝ] E :=
  (T (z.1 • z.2)).inverse.comp
    (ContinuousLinearMap.id ℝ E + z.1 • Γ (z.1 • z.2) z.2)
def fa8 (Γ : E → E →L[ℝ] E →L[ℝ] E)
    (T : E → E →L[ℝ] E) (z : ℝ × E) : E →L[ℝ] E :=
  let x := z.1 • z.2
  let v := z.2
  (T x).inverse.comp
    ((((fderiv ℝ Γ x).flip v).flip v - (fderiv ℝ Γ x v).flip v +
      (Γ x).flip (Γ x v v) - (Γ x v).comp ((Γ x).flip v)).comp (T x))
@[simp] theorem nYT
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (T : E → E →L[ℝ] E)
    (z : ℝ × E) (w : E) :
    fa8 Γ T z w = (T (z.1 • z.2)).inverse
      (aWd Γ (z.1 • z.2) (T (z.1 • z.2) w) z.2 z.2) := rfl
variable [CompleteSpace E]
theorem nYU
    {T : E → E →L[ℝ] E} (hT : Qg ℝ ∞ T)
    (hTi : ∀ x, (T x).IsInvertible) : Qg ℝ ∞ (dx9 T) := by
  have hi : Qg ℝ ∞ (fun x => (T x).inverse) := by
    rw [contDiff_iff_contDiffAt]
    exact fun x => (hTi x).contDiffAt_map_inverse.comp x hT.contDiffAt
  exact contDiff_fst.smul (hi.comp (contDiff_fst.smul contDiff_snd))
theorem nYV
    {Γ : E → E →L[ℝ] E →L[ℝ] E} (hΓ : Qg ℝ ∞ Γ)
    {T : E → E →L[ℝ] E} (hT : Qg ℝ ∞ T)
    (hTi : ∀ x, (T x).IsInvertible) :
    Qg ℝ ∞ (eom Γ T) := by
  have hi : Qg ℝ ∞ (fun x => (T x).inverse) := by
    rw [contDiff_iff_contDiffAt]
    exact fun x => (hTi x).contDiffAt_map_inverse.comp x hT.contDiffAt
  exact (hi.comp (contDiff_fst.smul contDiff_snd)).clm_comp
    (contDiff_const.add (contDiff_fst.smul
      ((hΓ.comp (contDiff_fst.smul contDiff_snd)).clm_apply contDiff_snd)))
theorem nYW
    {Γ : E → E →L[ℝ] E →L[ℝ] E} (hΓ : Qg ℝ ∞ Γ)
    {T : E → E →L[ℝ] E} (hT : Qg ℝ ∞ T)
    (hTi : ∀ x, (T x).IsInvertible) :
    Qg ℝ ∞ (fa8 Γ T) := by
  have hi : Qg ℝ ∞ (fun x => (T x).inverse) := by
    rw [contDiff_iff_contDiffAt]
    exact fun x => (hTi x).contDiffAt_map_inverse.comp x hT.contDiffAt
  have hd : ContDiff ℝ ∞ (fderiv ℝ Γ) := hΓ.fderiv_right (by simp)
  have hf : Qg ℝ ∞ (fun A : E →L[ℝ] E →L[ℝ] E => A.flip) :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E E).contDiff
  have hf' : Qg ℝ ∞ (fun A : E →L[ℝ] E →L[ℝ] E →L[ℝ] E => A.flip) :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E (E →L[ℝ] E)).contDiff
  have hq : Qg ℝ ∞ (fun z : ℝ × E => z.1 • z.2) :=
    contDiff_fst.smul contDiff_snd
  have hgp := hΓ.comp hq
  have hdp := hd.comp hq
  exact (hi.comp hq).clm_comp
    (((((hf.comp ((hf'.comp hdp).clm_apply contDiff_snd)).clm_apply contDiff_snd).sub
      ((hf.comp (hdp.clm_apply contDiff_snd)).clm_apply contDiff_snd)).add
      ((hf.comp hgp).clm_apply ((hgp.clm_apply contDiff_snd).clm_apply contDiff_snd))).sub
      ((hgp.clm_apply contDiff_snd).clm_comp
        ((hf.comp hgp).clm_apply contDiff_snd)) |>.clm_comp (hT.comp hq))
variable [FiniteDimensional ℝ E]
theorem sYH
    {Γ : E → E →L[ℝ] E →L[ℝ] E} (hΓ : Qg ℝ ∞ Γ)
    (ow : ∀ x : E, ∀ t : ℝ, Γ (t • x) x x = 0)
    {T : E → E →L[ℝ] E} (hTv : ∀ x v, T x v = field Γ v x)
    (z : ℝ × E) (w : E) :
    fa8 Γ T z w =
      fFa Γ T (z.1 • z.2) w z.2 z.2 := by
  simp only [nYT, kOv,
    nYO hΓ ow hTv]
theorem nYX
    {Γ : E → E →L[ℝ] E →L[ℝ] E} (hΓ : Qg ℝ ∞ Γ)
    (hsymm : ∀ x v w : E, Γ x v w = Γ x w v)
    (ow : ∀ x : E, ∀ t : ℝ, Γ (t • x) x x = 0)
    {T : E → E →L[ℝ] E} (hT : Qg ℝ ∞ T)
    (hTi : ∀ x, (T x).IsInvertible)
    (hTv : ∀ x v, T x v = field Γ v x) (z : ℝ × E) :
    Poincare.ODE.Parameter.ckF (dx9 T) z =
        eom Γ T z ∧
      Poincare.ODE.Parameter.ckF (eom Γ T) z =
        -(fa8 Γ T z).comp (dx9 T z) := by
  let q : ℝ × E → E := fun p => p.1 • p.2
  let S : ℝ × E → E →L[ℝ] E := fun p => T (q p)
  have hq : Qg ℝ ∞ q := contDiff_fst.smul contDiff_snd
  have hS : Qg ℝ ∞ S := hT.comp hq
  have hpar : fderiv ℝ S z (1, 0) =
      -(Γ (q z) (fderiv ℝ q z (1, 0))).comp (S z) := by
    rw [show S = T ∘ q from rfl,
      fderiv_comp z ((hT.differentiable (by simp)).differentiableAt)
        ((hq.differentiable (by simp)).differentiableAt)]
    simp only [ContinuousLinearMap.comp_apply, q, goj,
      smul_zero, one_smul, zero_add]
    exact kOy hΓ hT hTv z.2 z.1
  have abx : (fun p => fderiv ℝ q p (1, 0)) = fun p => p.2 := by
    funext p
    simp only [q, goj, smul_zero, one_smul, zero_add]
  have hacc (p : ℝ × E) :
      aco Γ q (fun r => fderiv ℝ q r (1, 0)) (1, 0) p = 0 := by
    rw [abx, aco, hasFDerivAt_snd.fderiv]
    simp only [q, goj, smul_zero, one_smul, zero_add,
      ow]
    exact zero_add (0 : E)
  have hJ := nYU hT hTi
  have hV := nYV hΓ hT hTi
  have bdo {F : ℝ × E → E →L[ℝ] E} (hF : Qg ℝ ∞ F) (w : E) :
      fderiv ℝ (fun p => F p w) z (1, 0) =
        Poincare.ODE.Parameter.ckF F z w := by
    rw [((hF.differentiable (by simp)).differentiableAt.hasFDerivAt.clm_apply
      (hasFDerivAt_const w z)).fderiv]
    simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
    rfl
  have hjac (w : E) :
      aco Γ q (aco Γ q (fun p => p.1 • w) (1, 0)) (1, 0) z =
        -aWd Γ (q z) (z.1 • w) z.2 z.2 := by
    have he : (fun p => fderiv ℝ q p (0, w)) = fun p => p.1 • w := by
      funext p
      simp only [q, goj, zero_smul, add_zero]
    have h := nYY
      (hq.contDiffAt.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 3))
      ((hΓ.differentiable (by simp)).differentiableAt)
      (Filter.Eventually.of_forall fun p => hsymm (q p))
      (Filter.Eventually.of_forall hacc) (ds := (0, w)) (p := z)
    rw [he] at h
    simp only [q, goj, smul_zero, zero_smul,
      one_smul, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  have hDV (w : E) : aco Γ q (fun p => p.1 • w) (1, 0) =
      fun p => w + Γ (q p) p.2 (p.1 • w) := by
    funext p
    rw [aco, fderiv_fun_smul differentiableAt_fst (differentiableAt_const w)]
    simp only [fderiv_const_apply, smul_zero, zero_add, hasFDerivAt_fst.fderiv,
      q, goj, one_smul]
    change (1 : ℝ) • w + _ = w + _
    rw [one_smul]
  constructor
  · ext w
    rw [← bdo hJ w]
    have he : (fun p => dx9 T p w) =
        fun p => (S p).inverse (p.1 • w) := by
      funext p
      simp only [dx9, smul_apply, map_smul, S, q]
    have hw : Qg ℝ ∞ (fun p : ℝ × E => p.1 • w) :=
      contDiff_fst.smul contDiff_const
    rw [he, jjH (V := fun p => p.1 • w)
      ((hw.differentiable (by simp)).differentiableAt)
      ((hS.differentiable (by simp)).differentiableAt) (hTi (q z)) hpar, hDV]
    simp only [eom, ContinuousLinearMap.comp_apply,
      add_apply, ContinuousLinearMap.id_apply, smul_apply,
      map_smul, S, q]
  · ext w
    rw [← bdo hV w]
    have he : (fun p => eom Γ T p w) =
        fun p => (S p).inverse (aco Γ q (fun r => r.1 • w) (1, 0) p) := by
      rw [hDV]
      funext p
      simp only [eom, ContinuousLinearMap.comp_apply,
        add_apply, ContinuousLinearMap.id_apply, smul_apply,
        map_smul, S, q]
    have hw : Qg ℝ ∞ (fun p : ℝ × E => p.1 • w) :=
      contDiff_fst.smul contDiff_const
    rw [he, jjH
      (V := aco Γ q (fun r => r.1 • w) (1, 0))
      ((dxL hΓ.contDiffAt hq.contDiffAt
        hw.contDiffAt (1, 0)).differentiableAt (by simp))
      ((hS.differentiable (by simp)).differentiableAt) (hTi (q z)) hpar, hjac]
    simp only [neg_apply, ContinuousLinearMap.comp_apply, nYT,
      dx9, smul_apply, ← map_smul,
      (hTi (q z)).self_apply_inverse, map_neg, S, q]
omit [CompleteSpace E] [FiniteDimensional ℝ E] in
@[simp] theorem sYI
    (T : E → E →L[ℝ] E) (x : E) : dx9 T (0, x) = 0 := by
  simp [dx9]
omit [CompleteSpace E] [FiniteDimensional ℝ E] in
@[simp] theorem sYJ
    (T : E → E →L[ℝ] E) (x : E) :
    dx9 T (1, x) = (T x).inverse := by
  simp [dx9]
omit [FiniteDimensional ℝ E] in
theorem sYK
    {Γ : E → E →L[ℝ] E →L[ℝ] E} (hΓ : Qg ℝ ∞ Γ)
    {T : E → E →L[ℝ] E} (hTv : ∀ x v, T x v = field Γ v x) (x : E) :
    eom Γ T (0, x) = ContinuousLinearMap.id ℝ E := by
  have hT0 : T 0 = ContinuousLinearMap.id ℝ E := by
    ext v
    simpa only [ContinuousLinearMap.id_apply, goh hΓ] using hTv 0 v
  simp [eom, hT0]
theorem sYL
    {Γ : E → E →L[ℝ] E →L[ℝ] E} (hΓ : Qg ℝ ∞ Γ)
    (hsymm : ∀ x v w : E, Γ x v w = Γ x w v)
    (ow : ∀ x : E, ∀ t : ℝ, Γ (t • x) x x = 0)
    {T : E → E →L[ℝ] E} (hT : Qg ℝ ∞ T)
    (hTi : ∀ x, (T x).IsInvertible)
    (hTv : ∀ x v, T x v = field Γ v x)
    {U : Set E} (hU : IsOpen U) (m : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ j ≤ m, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ U,
      ‖iteratedFDeriv ℝ j (fun y => fa8 Γ T (t, y)) x‖ ≤ C)
    {x : E} (hx : x ∈ U) :
    ‖iteratedFDeriv ℝ m (fun y => (T y).inverse) x‖ ≤
      Real.exp ((2 : ℝ) ^ m * max 1 C) := by
  have hJ := nYU hT hTi
  have hV := nYV hΓ hT hTi
  have hb := Poincare.ODE.Jacobi.sYM
    m (a := 0) (b := 1) zero_le_one hC hU isOpen_univ (subset_univ _)
    (nYW hΓ hT hTi).contDiffOn hJ.contDiffOn hV.contDiffOn
    (fun z _ => (nYX hΓ hsymm ow hT hTi hTv z).1)
    (fun z _ => (nYX hΓ hsymm ow hT hTi hTv z).2)
    (fun y _ => sYI T y)
    (fun y _ => sYK hΓ hTv y) hbound
    (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩) hx
  let π : ((E →L[ℝ] E) × (E →L[ℝ] E)) →L[ℝ] (E →L[ℝ] E) :=
    ContinuousLinearMap.fst ℝ _ _
  have hpair : Qg ℝ ∞ (fun y =>
      (dx9 T (1, y), eom Γ T (1, y))) :=
    (hJ.comp (contDiff_const.prodMk contDiff_id)).prodMk
      (hV.comp (contDiff_const.prodMk contDiff_id))
  have r8 := π.norm_iteratedFDeriv_comp_left (x := x) hpair.contDiffAt
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl m)
  have hπ : ‖π‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun p => by change ‖p.1‖ ≤ 1 * ‖p‖; simpa only [one_mul] using norm_fst_le p)
  have hh := r8.trans (mul_le_mul_of_nonneg_right hπ (norm_nonneg _))
  change ‖iteratedFDeriv ℝ m (fun y => dx9 T (1, y)) x‖ ≤
    1 * ‖iteratedFDeriv ℝ m (fun y =>
      (dx9 T (1, y), eom Γ T (1, y))) x‖ at hh
  rw [one_mul] at hh
  simpa only [sYJ, sub_zero, mul_one] using hh.trans hb
end PoincareMT.abq
end
end
section
noncomputable section
set_option maxHeartbeats 800000
open scoped Manifold ContDiff BigOperators
namespace PoincareMT.abq
open Poincare.Riemannian.aVo
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {g : RiemannianMetric n (Qa ℝ (Fin n))}
theorem jjK
    (D : aO g)
    (b : Qx (Fin n) ℝ (Qa ℝ (Fin n)))
    {T : Qa ℝ (Fin n) → Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n)}
    (hTv : ∀ x v, T x v = field (aaZ g.jd) v x)
    (m : ℕ) (v : Fin (4 + m) → Qa ℝ (Fin n))
    (x : Qa ℝ (Fin n)) (i : Fin (4 + m)) :
    bu7 D m v x =
      ∑ a, b.repr (v i) a * bu7 D m (Function.update v i (b a)) x := by
  classical
  obtain ⟨A, hA⟩ := (D.bdw
    D.cYF m).1 x
  have he : T x (v i) = ∑ a, b.repr (v i) a • T x (b a) := by
    simpa only [map_sum, map_smul] using congrArg (T x) (b.sum_repr (v i)).symm
  have h := congrArg (fun w => A (Function.update (fun j => T x (v j)) i w)) he
  simp only [Function.update_eq_self, MultilinearMap.map_update_sum,
    MultilinearMap.map_update_smul, smul_eq_mul] at h
  simp only [bu7, ← hTv, hA]
  refine h.trans (Finset.sum_congr rfl fun a _ => ?_)
  congr 2
  funext j
  by_cases hj : j = i <;> simp [hj]
theorem sYU
    (D : aO g)
    (b : Qx (Fin n) ℝ (Qa ℝ (Fin n)))
    {T : Qa ℝ (Fin n) → Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n)}
    (hTv : ∀ x v, T x v = field (aaZ g.jd) v x)
    (x u v w z : Qa ℝ (Fin n)) :
    bu7 D 0 ![u, v, w, z] x =
      ∑ i, ∑ k, b.repr u i * (b.repr v k *
        bu7 D 0 ![b i, b k, w, z] x) := by
  classical
  have fO (a) : Function.update ![u, v, w, z] (0 : Fin 4) (b a) = ![b a, v, w, z] := by
    ext j
    fin_cases j <;> simp
  have kJ (a k) : Function.update ![b a, v, w, z] (1 : Fin 4) (b k) =
      ![b a, b k, w, z] := by
    ext j
    fin_cases j <;> simp
  rw [jjK D b hTv 0 ![u, v, w, z] x 0]
  simp only [Matrix.cons_val_zero, fO]
  apply Finset.sum_congr rfl
  intro a _
  rw [jjK D b hTv 0 ![b a, v, w, z] x 1]
  simp only [Matrix.cons_val_one, kJ, Finset.mul_sum]
  rfl
theorem sYV
    (D : aO g)
    (b : Qx (Fin n) ℝ (Qa ℝ (Fin n)))
    {T : Qa ℝ (Fin n) → Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n)}
    (hTv : ∀ x v, T x v = field (aaZ g.jd) v x)
    (x u v w : Qa ℝ (Fin n)) :
    bu7 D 0 ![u, v, w, v] x =
      ∑ i, ∑ k, b.repr v i * (b.repr v k *
        bu7 D 0 ![u, b i, w, b k] x) := by
  classical
  have fO (a) : Function.update ![u, v, w, v] (1 : Fin 4) (b a) = ![u, b a, w, v] := by
    ext j
    fin_cases j <;> simp
  have kJ (a k) : Function.update ![u, b a, w, v] (3 : Fin 4) (b k) =
      ![u, b a, w, b k] := by
    ext j
    fin_cases j <;> simp
  rw [jjK D b hTv 0 ![u, v, w, v] x 1]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, fO]
  apply Finset.sum_congr rfl
  intro a _
  rw [jjK D b hTv 0 ![u, b a, w, v] x 3]
  simp only [Matrix.cons_val_three, kJ, Finset.mul_sum]
  rfl
end PoincareMT.abq
end
end
section
noncomputable section
set_option maxSynthPendingDepth 8
open Set Filter
open scoped ContDiff Topology Manifold
namespace PoincareMT.abq
variable {n : ℕ}
private def sY5
    (B : Qa ℝ (Fin n) → Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] ℝ)
    (hB : Qg ℝ ∞ B)
    (hsymm : ∀ x v w, B x v w = B x w v)
    (hpos : ∀ x v, v ≠ 0 → 0 < B x v v) :
    RiemannianMetric n (Qa ℝ (Fin n)) where
  inner := B
  symm := hsymm
  pos := hpos
  isVonNBounded x := by
    obtain ⟨c, hc, hbound⟩ := bVW
      (B := fun _ : Qa ℝ (Fin n) => B x) (K := {x})
      isCompact_singleton continuousOn_const (fun _ _ => hpos x)
    change Bornology.IsVonNBounded ℝ {v : EuclideanSpace ℝ (Fin n) | B x v v < 1}
    apply (NormedSpace.isVonNBounded_closedBall ℝ (Qa ℝ (Fin n)) (c⁻¹ + 1)).subset
    intro v hv
    change B x v v < 1 at hv
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖v‖ ^ 2 < c⁻¹ := by
      rw [inv_eq_one_div, lt_div_iff₀ hc]
      nlinarith [hbound x (mem_singleton x) v]
    nlinarith [sq_nonneg (‖v‖ - 1 / 2)]
  contMDiff := by
    intro x
    rw [Bundle.contMDiffAt_section]
    convert! hB.contDiffAt.contMDiffAt using 1
    ext y v w
    simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, TangentSpace]
theorem fa2
    {r s R : ℝ} (hr : 0 < r) (hrs : r < s) (hsR : s < R)
    (B : Qa ℝ (Fin n) → Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] ℝ)
    (hB : Qw ℝ ∞ B (Metric.ball (0 : Qa ℝ (Fin n)) R))
    (hsymm : ∀ x ∈ Metric.ball (0 : Qa ℝ (Fin n)) R,
      ∀ v w, B x v w = B x w v)
    (hpos : ∀ x ∈ Metric.ball (0 : Qa ℝ (Fin n)) R,
      ∀ v, v ≠ 0 → 0 < B x v v)
    (afr : ∀ x ∈ Metric.ball (0 : Qa ℝ (Fin n)) R, ∀ w,
      B x x w = inner ℝ x w) :
    ∃ (g : RiemannianMetric n (Qa ℝ (Fin n)))
      (_D : aO g),
      (∀ x ∈ Metric.closedBall (0 : Qa ℝ (Fin n)) r,
        g.jd x = B x) ∧
      (∀ x w, g.jd x x w = inner ℝ x w) := by
  let E := Qa ℝ (Fin n)
  let f : ContDiffBump (0 : E) :=
    ⟨r, s, hr, hrs⟩
  let δ : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  let C : E → E →L[ℝ] E →L[ℝ] ℝ :=
    fun x => f x • B x + (1 - f x) • δ
  have hCa (x v w : E) :
      C x v w = f x * B x v w + (1 - f x) * inner ℝ v w := rfl
  have hfs : Qg ℝ ∞ (fun x : E => f x) := f.contDiff
  have fFd (x : E) (hx : x ∈ tsupport f) :
      x ∈ Metric.ball (0 : E) R := by
    rw [f.tsupport_eq] at hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt hx hsR
  have hC : Qg ℝ ∞ C := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    have fO : Qh ℝ ∞ (fun y : E => f y • B y) x := by
      by_cases hx : x ∈ tsupport f
      · exact hfs.contDiffAt.smul ((hB x (fFd x hx)).contDiffAt
          (Metric.isOpen_ball.mem_nhds (fFd x hx)))
      · apply (contDiffAt_const (c := (0 : E →L[ℝ] E →L[ℝ] ℝ))).congr_of_eventuallyEq
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
        simp [hy]
    exact fO.add ((contDiffAt_const.sub hfs.contDiffAt).smul contDiffAt_const)
  have hCs : ∀ x v w, C x v w = C x w v := by
    intro x v w
    rw [hCa, hCa]
    by_cases hx : f x = 0
    · simp [hx, real_inner_comm]
    · have hxU : x ∈ Metric.ball (0 : E) R :=
        fFd x (subset_tsupport f (Function.mem_support.mpr hx))
      rw [hsymm x hxU v w, real_inner_comm v w]
  have hCp : ∀ x v, v ≠ 0 → 0 < C x v v := by
    intro x v hv
    rw [hCa]
    by_cases hx : f x = 0
    · simpa [hx] using real_inner_self_pos.mpr hv
    · have hxU : x ∈ Metric.ball (0 : E) R :=
        fFd x (subset_tsupport f (Function.mem_support.mpr hx))
      have hfp : 0 < f x := lt_of_le_of_ne f.nonneg (Ne.symm hx)
      have hnonneg : 0 ≤ (1 - f x) * inner ℝ v v :=
        mul_nonneg (sub_nonneg.mpr f.le_one) real_inner_self_nonneg
      exact add_pos_of_pos_of_nonneg (mul_pos hfp (hpos x hxU v hv)) hnonneg
  let g := sY5 C hC hCs hCp
  let D : aO g := g.a6k
  refine ⟨g, D, ?_, ?_⟩
  · intro x hx
    change C x = B x
    ext v w
    rw [hCa, f.one_of_mem_closedBall hx]
    ring
  · intro x w
    change C x x w = inner ℝ x w
    rw [hCa]
    by_cases hx : f x = 0
    · simp [hx]
    · have hxU : x ∈ Metric.ball (0 : E) R :=
        fFd x (subset_tsupport f (Function.mem_support.mpr hx))
      rw [afr x hxU w]
      ring
end PoincareMT.abq
end
end
section
noncomputable section
open scoped ContDiff BigOperators
namespace PoincareMT.abq
variable {E P : Type*} [Qj E] [InnerProductSpace ℝ E]
  [Qj P] [Qs ℝ P]
theorem sZi {n : ℕ} (b : Qx (Fin n) ℝ E)
    (L : E →L[ℝ] E) :
    L = ∑ i, ∑ a, inner ℝ (b a) (L (b i)) • InnerProductSpace.rankOne ℝ (b a) (b i) := by
  classical
  let : Qj (E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
  let : Qs ℝ (E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
  ext w
  calc
    L w = ∑ i, b.repr w i • L (b i) := by
      simpa only [map_sum, map_smul] using congrArg L (b.sum_repr w).symm
    _ = ∑ i, ∑ a, inner ℝ (b a) (L (b i)) •
        (InnerProductSpace.rankOne ℝ (b a) (b i) w) := by
      apply Finset.sum_congr rfl
      intro i _
      nth_rw 1 [← b.sum_repr (L (b i))]
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro a _
      simp only [OrthonormalBasis.repr_apply_apply, InnerProductSpace.rankOne_apply,
        smul_smul]
      congr 1
      ring
    _ = _ := by simp only [sum_apply, smul_apply]
theorem sY7 {n : ℕ}
    (b : Qx (Fin n) ℝ E) {F : P → E →L[ℝ] E}
    (hF : Qg ℝ ∞ F) (m : ℕ) {x : P} {C : ℝ}
    (h : ∀ i a, ‖iteratedFDeriv ℝ m (fun y => inner ℝ (b a) (F y (b i))) x‖ ≤ C) :
    ‖iteratedFDeriv ℝ m F x‖ ≤ n * n * C := by
  classical
  let : Qj (E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
  let : Qs ℝ (E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
  have hm : (m : ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl m
  let c (i a : Fin n) (y : P) := inner ℝ (b a) (F y (b i))
  have hc (i a) : Qg ℝ ∞ (c i a) :=
    (innerSL ℝ (b a)).contDiff.comp (hF.clm_apply contDiff_const)
  let f (i a : Fin n) (y : P) := c i a y • InnerProductSpace.rankOne ℝ (b a) (b i)
  have hf (i a) : Qg ℝ ∞ (f i a) := (hc i a).smul contDiff_const
  have hb (i a) : ‖iteratedFDeriv ℝ m (f i a) x‖ ≤ C := by
    let L : ℝ →L[ℝ] (E →L[ℝ] E) :=
      (ContinuousLinearMap.id ℝ ℝ).smulRight (InnerProductSpace.rankOne ℝ (b a) (b i))
    have hL : ‖L‖ = 1 := by
      simp only [L, ContinuousLinearMap.norm_smulRight_apply,
        ContinuousLinearMap.norm_id, InnerProductSpace.norm_rankOne, b.norm_eq_one, mul_one]
    have hh := L.norm_iteratedFDeriv_comp_left (x := x) (hc i a).contDiffAt hm
    rw [hL, one_mul] at hh
    exact hh.trans (h i a)
  have hi (i) := cyM
    (fun a => ((hf i a).of_le hm).contDiffAt) (hb i)
  have hall := cyM
    (fun i => ContDiffAt.sum (fun a _ => ((hf i a).of_le hm).contDiffAt)) hi
  have he : (fun y => ∑ i, ∑ a, f i a y) = F :=
    funext fun y => (sZi b (F y)).symm
  rw [he] at hall
  simpa only [Fintype.card_fin, mul_assoc] using hall
end PoincareMT.abq
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.atf
open abq ah8 Poincare.Riemannian.aVo
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {g : RiemannianMetric n (Qa ℝ (Fin n))}
private theorem fa3 :
    Qg ℝ ∞ (aaZ g.jd) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  exact aOg (g.afL x)
    (g.akx x)
private theorem nZG {R : ℝ} {x : Qa ℝ (Fin n)}
    (hx : x ∈ Metric.ball 0 R) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    t • x ∈ Metric.ball 0 R := by
  simp only [Metric.mem_ball, dist_zero_right] at hx ⊢
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg x) ht.2).trans_lt hx
private theorem gof (x v w : Qa ℝ (Fin n)) :
    g.inner x (field (aaZ g.jd) v x)
      (field (aaZ g.jd) w x) = g.inner 0 v w := by
  have hB (y) := (g.afL y).differentiableAt (by simp)
  have lV (z u a b : Qa ℝ (Fin n)) :
      fderiv ℝ (fun y => g.jd y a b) z u =
        g.jd z
            (aaZ g.jd z u a) b +
          g.jd z a
            (aaZ g.jd z u b) := by
    have hd := (((hB z).hasFDerivAt.clm_apply (hasFDerivAt_const a z)).clm_apply
      (hasFDerivAt_const b z)).fderiv
    have happ : fderiv ℝ (fun y => g.jd y a b) z u =
        fderiv ℝ g.jd z u a b := by
      simpa only [ContinuousLinearMap.comp_zero, zero_add,
        ContinuousLinearMap.flip_apply] using congrArg (fun L => L u) hd
    rw [happ]
    exact djO (hB z) (g.akx z)
      (Filter.Eventually.of_forall fun y c d => g.symm y c d) a b u
  exact nYL fa3 isOpen_univ
    (fun y _ => (hB y).differentiableWithinAt) (fun z _ => lV z)
    x (fun _ _ => mem_univ _) v w
private theorem jjF
    (h0 : ∀ v w : Qa ℝ (Fin n), g.inner 0 v w = inner ℝ v w)
    (x v : Qa ℝ (Fin n)) :
    g.cV x (field (aaZ g.jd) v x) = ‖v‖ := by
  unfold RiemannianMetric.cV
  rw [gof, h0, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg v)]
private theorem kOQ
    (h0 : ∀ v w : Qa ℝ (Fin n), g.inner 0 v w = inner ℝ v w)
    {T : Qa ℝ (Fin n) → Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n)}
    (hTi : ∀ x, (T x).IsInvertible)
    (hTv : ∀ x v, T x v = field (aaZ g.jd) v x)
    (x v : Qa ℝ (Fin n)) :
    ‖(T x).inverse v‖ = g.cV x v := by
  have h := jjF h0 x ((T x).inverse v)
  rw [← hTv, (hTi x).self_apply_inverse] at h
  exact h.symm
private theorem nZH (D : aO g)
    (x v w : Qa ℝ (Fin n)) :
    D.connection (field (aaZ g.jd) v) x w =
      awb (aaZ g.jd)
        (field (aaZ g.jd) v) x w := by
  rw [D.buP
    ((dNl fa3 v).differentiable (by simp) x)]
  change _ + D.connection (fun _ => _) x w = _
  rw [D.bbL]
  rfl
theorem nZI (D : aO g)
    (h0 : ∀ v w : Qa ℝ (Fin n), g.inner 0 v w = inner ℝ v w)
    {R K A : ℝ} (hK : 0 ≤ K) (hA : 0 ≤ A)
    (kq : ∀ x ∈ Metric.ball 0 R, D.iQ x ≤ K)
    (d7 : ∀ x ∈ Metric.ball 0 R, ∀ v : Qa ℝ (Fin n),
      g.cV x v ≤ A * ‖v‖)
    {x : Qa ℝ (Fin n)} (hx : x ∈ Metric.ball 0 R)
    (v w : Qa ℝ (Fin n)) :
    g.cV x
        (D.connection (field (aaZ g.jd) v) x w) ≤
      K * A ^ 2 * ‖x‖ * ‖w‖ * ‖v‖ := by
  rw [nZH]
  let Γ := aaZ g.jd
  have hΓ : Qg ℝ ∞ Γ := fa3
  obtain ⟨T, hT, _, hTv, hTi, hint⟩ := sZn hΓ
  rw [← kOQ h0 hTi hTv, hint]
  have hbound (t : ℝ) (ht : t ∈ Set.uIoc (0 : ℝ) 1) :
      ‖(T (t • x)).inverse
        (aWd Γ (t • x) x (t • w) (field Γ v (t • x)))‖ ≤
        K * A ^ 2 * ‖x‖ * ‖w‖ * ‖v‖ := by
    have ht' : t ∈ Icc (0 : ℝ) 1 := by
      rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      exact ⟨ht.1.le, ht.2⟩
    have htx := nZG hx ht'
    rw [kOQ h0 hTi hTv]
    have hR : aWd Γ (t • x) x (t • w) (field Γ v (t • x)) =
        D.curvature (t • x) x (t • w) (field Γ v (t • x)) := by
      rw [← dxM
        ((hΓ.differentiable (by simp)).differentiableAt), fa4 D]
    rw [hR]
    have hv : g.cV (t • x) (field Γ v (t • x)) = ‖v‖ :=
      jjF h0 (t • x) v
    have hw : g.cV (t • x) (t • w) ≤ A * ‖w‖ := by
      apply (d7 _ htx _).trans
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht'.1]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (norm_nonneg w) ht'.2) hA
    calc
      _ ≤ D.iQ (t • x) * g.cV (t • x) x *
          g.cV (t • x) (t • w) * ‖v‖ := by
        simpa only [hv] using
          D.g7Q (t • x) x (t • w) (field Γ v (t • x))
      _ ≤ K * (A * ‖x‖) * (A * ‖w‖) * ‖v‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg v)
        exact mul_le_mul
          (mul_le_mul (kq _ htx) (d7 _ htx x) (Real.sqrt_nonneg _) hK)
          hw (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by ring
  simpa only [sub_zero, abs_one, mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const hbound
theorem nZJ (D : aO g)
    (afr : ∀ x w, g.jd x x w = inner ℝ x w)
    {R K A : ℝ} (hK : 0 ≤ K) (hA : 0 ≤ A)
    (kq : ∀ x ∈ Metric.ball 0 R, D.iQ x ≤ K)
    (d7 : ∀ x ∈ Metric.ball 0 R, ∀ v : Qa ℝ (Fin n),
      g.cV x v ≤ A * ‖v‖) :
    ∃ T : Qa ℝ (Fin n) → Qa ℝ (Fin n) →L[ℝ]
        Qa ℝ (Fin n),
      Qg ℝ ∞ T ∧ T 0 = ContinuousLinearMap.id ℝ _ ∧
      (∀ x, (T x).IsInvertible) ∧
      (∀ x v w, g.inner x (T x v) (T x w) = inner ℝ v w) ∧
      (∀ x ∈ Metric.ball 0 R, ∀ v w,
        g.cV x (D.connection (fun y => T y v) x w) ≤
          K * A ^ 2 * ‖x‖ * ‖w‖ * ‖v‖) ∧
      (∀ x ∈ Metric.ball 0 R, ∀ w,
        ‖(T x).inverse w - w‖ ≤ K * A ^ 2 * ‖x‖ ^ 2 * ‖w‖) := by
  let Γ := aaZ g.jd
  have hΓ : Qg ℝ ∞ Γ := fa3
  have h0 : ∀ v w : Qa ℝ (Fin n), g.inner 0 v w = inner ℝ v w :=
    g.kOR afr
  have hB : Qg ℝ ∞ g.jd :=
    contDiff_iff_contDiffAt.mpr g.afL
  have hsymm : ∀ x v w, Γ x v w = Γ x w v := by
    intro x v w
    exact cqW (hB.differentiable (by simp) x)
      (Filter.Eventually.of_forall fun y u z => g.symm y u z) v w
  have ow : ∀ x : Qa ℝ (Fin n), ∀ t : ℝ, Γ (t • x) x x = 0 :=
    fE8 hB g.akx
      (fun x v w => g.symm x v w) afr
  obtain ⟨T, hT, hT0, hTv, hTi, _⟩ := jjJ hΓ
  refine ⟨T, hT, hT0, hTi, ?_, ?_, ?_⟩
  · intro x v w
    rw [hTv, hTv, gof, h0]
  · intro x hx v w
    have heq : (fun y => T y v) = field Γ v := funext fun y => hTv y v
    rw [heq]
    exact nZI D h0 hK hA kq d7 hx v w
  · intro x hx w
    rw [sZh hΓ hsymm ow hT hTi hTv, add_sub_cancel_left]
    have hbound (t : ℝ) (ht : t ∈ Set.uIoc (0 : ℝ) 1) :
        ‖eol Γ T (t • x) w (t • x)‖ ≤
          K * A ^ 2 * ‖x‖ ^ 2 * ‖w‖ := by
      have ht' : t ∈ Icc (0 : ℝ) 1 := by
        rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        exact ⟨ht.1.le, ht.2⟩
      have htx : ‖t • x‖ ≤ ‖x‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht'.1]
        exact mul_le_of_le_one_left (norm_nonneg x) ht'.2
      rw [kOw hT hTv,
        kOQ h0 hTi hTv,
        ← nZH]
      calc
        _ ≤ K * A ^ 2 * ‖t • x‖ * ‖w‖ * ‖t • x‖ :=
          nZI D h0 hK hA kq d7
            (nZG hx ht') (t • x) w
        _ ≤ K * A ^ 2 * ‖x‖ * ‖w‖ * ‖x‖ := by gcongr
        _ = K * A ^ 2 * ‖x‖ ^ 2 * ‖w‖ := by ring
    simpa only [sub_zero, abs_one, mul_one] using
      intervalIntegral.norm_integral_le_of_norm_le_const hbound
end PoincareMT.atf
end
end
section
noncomputable section
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.atf
theorem s38 {n : ℕ} (hn : 2 ≤ n)
    {ε : ℝ} (hε : 0 < ε) :
    let V := EuclideanSpace ℝ (Fin n)
    let B₀ : V →L[ℝ] V →L[ℝ] ℝ := innerSL ℝ
    ∃ δ : ℝ, 0 < δ ∧ ∀ R a b K : ℝ,
      0 < R → R ≤ 1 → 0 < a → 0 ≤ b → 0 ≤ K →
      ∃ L : ℝ, 0 < L ∧
      ∀ (g : RiemannianMetric n V) (D : aO g),
        (∀ x ∈ Metric.ball 0 R, ∀ v : V,
          a * ‖v‖ ^ 2 ≤ g.jd x v v ∧
            g.jd x v v ≤ b * ‖v‖ ^ 2) →
        (∀ x ∈ Metric.ball 0 R, D.iQ x ≤ K) →
        (∀ x ∈ Metric.ball 0 R, ∀ i : Fin n,
          D.laplacian (fun y : V => y i) x = 0) →
        (∀ x ∈ Metric.ball 0 R, ‖g.jd x - B₀‖ < δ) →
        ∃ E : V → V →L[ℝ] V,
          ContDiff ℝ ∞ E ∧ HasCompactSupport E ∧
          (∀ x ∈ Metric.closedBall 0 (R / 32),
            E x = ContinuousLinearMap.id ℝ V - g.a7y x) ∧
          (∀ x, ‖E x‖ ≤ ε) ∧ (∀ x, ‖fderiv ℝ E x‖ ≤ L) := by
  obtain ⟨δ, hδ, hcoeff⟩ := n1u hn hε
  refine ⟨δ, hδ, fun R a b K hR hR1 ha hb hK => ?_⟩
  obtain ⟨L, hL, hcoeff⟩ := hcoeff R a b K hR hR1 ha hb hK
  obtain ⟨C, hC, j8⟩ := kPb (n := n)
  let ρ := R / 16
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  obtain ⟨η, hη, hηc, hηS, cel, bbM, hl3⟩ := j8 0 ρ hρ
  refine ⟨L + C / ρ * ε, by positivity,
    fun g D hell kq ai3 iJ => ?_⟩
  obtain ⟨cQ, hder, _⟩ := hcoeff g D hell kq ai3 iJ
  let A := fun x => ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) -
    g.a7y x
  have hA : ContDiff ℝ ∞ A := contDiff_const.sub g.hlE
  have hsub : tsupport η ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (R / 8) :=
    hηS.trans (Metric.closedBall_subset_ball (by dsimp [ρ]; linarith))
  have bZt : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (R / 8) ⊆ Metric.ball 0 R :=
    Metric.ball_subset_ball (by linarith)
  have bBT (x) (hx : x ∈ tsupport η) : ‖A x‖ ≤ ε := by
    simpa only [A, norm_sub_rev] using (cQ x (bZt (hsub hx))).le
  have hlQ (x) (hx : x ∈ tsupport η) : ‖fderiv ℝ A x‖ ≤ L := by
    simpa only [A, fderiv_const_sub, norm_neg] using hder x (hsub hx)
  have fbf (x) : ‖η x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (cel x).1]
    exact (cel x).2
  refine ⟨fun x => η x • A x, hη.smul hA, hηc.smul_right, ?_, ?_, ?_⟩
  · intro x hx
    have hk8 : ρ / 2 = R / 32 := by dsimp [ρ]; ring
    have hx' : x ∈ Metric.closedBall 0 (ρ / 2) := by simpa only [hk8] using hx
    change η x • A x = A x
    rw [bbM x hx', one_smul]
  · intro x
    by_cases hx : x ∈ tsupport η
    · rw [norm_smul]
      exact (mul_le_mul (fbf x) (bBT x hx) (norm_nonneg _) zero_le_one).trans_eq
        (one_mul ε)
    · simp only [image_eq_zero_of_notMem_tsupport hx, zero_smul, norm_zero]
      exact hε.le
  · intro x
    by_cases hx : x ∈ tsupport η
    · rw [fderiv_fun_smul (hη.differentiable (by simp) x) (hA.differentiable (by simp) x)]
      calc
        _ ≤ ‖η x • fderiv ℝ A x‖ + ‖(fderiv ℝ η x).smulRight (A x)‖ := norm_add_le _ _
        _ = ‖η x‖ * ‖fderiv ℝ A x‖ + ‖fderiv ℝ η x‖ * ‖A x‖ := by
          rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply]
        _ ≤ 1 * L + (C / ρ) * ε := add_le_add
          (mul_le_mul (fbf x) (hlQ x hx) (norm_nonneg _) zero_le_one)
          (mul_le_mul (hl3 x) (bBT x hx) (norm_nonneg _) (by positivity))
        _ = _ := by ring
    · have hout : x ∉ tsupport (fun y => η y • A y) :=
        fun hx' => hx (tsupport_smul_subset_left η A hx')
      rw [fderiv_of_notMem_tsupport ℝ hout, norm_zero]
      positivity
end PoincareMT.atf
end
end
section
noncomputable section
open Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.aO.Dirichlet.Boundary
variable {n : ℕ} [NeZero n] {M : Type*} [Qb M]
  [Qk M] [Qq M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {Ω : Set M}
omit [NeZero n] in
private theorem tnU
    (hΩ : IsOpen Ω) (hc : Qi (closure Ω)) (v : Lp ℝ 2 g.e6)
    (hlocal : ∀ x ∈ closure Ω, ∃ V : Set M, IsOpen V ∧ x ∈ V ∧
      ∃ F : M → ℝ, Qn F V ∧
        Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ F (V ∩ Ω) ∧
        F =ᵐ[g.e6.restrict (V ∩ Ω)] (v : M → ℝ) ∧
        ∀ y ∈ V, y ∉ Ω → F y = 0) :
    ∃ F : M → ℝ, Qt F ∧ Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ F Ω ∧
      Qm F ∧ tsupport F ⊆ closure Ω ∧
      F =ᵐ[g.e6.restrict Ω] (v : M → ℝ) ∧
      ∀ x : M, x ∉ Ω → F x = 0 := by
  classical
  let : g.e6.IsOpenPosMeasure := b9a
  obtain ⟨U, hUs, bKY⟩ := fDO hΩ v (by
    intro x hx
    obtain ⟨V, hV, hxV, F, -, hFs, bBY, -⟩ := hlocal x (subset_closure hx)
    exact ⟨V ∩ Ω, hV.inter hΩ, ⟨hxV, hx⟩, inter_subset_right, F, hFs, bBY⟩)
  let F : M → ℝ := Ω.indicator U
  have hzero (x : M) (hx : x ∉ Ω) : F x = 0 := indicator_of_notMem hx U
  have hs : tsupport F ⊆ closure Ω := by
    apply closure_mono
    intro x hx
    by_contra hn
    exact hx (hzero x hn)
  have afe : Qt F := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ closure Ω
    · obtain ⟨V, hV, hxV, G, hGc, hGs, hE6, aoQ⟩ := hlocal x hx
      have hUG : EqOn U G (V ∩ Ω) :=
        Measure.eqOn_open_of_ae_eq
          (Filter.EventuallyEq.trans
            (ae_restrict_of_ae_restrict_of_subset inter_subset_right bKY) hE6.symm)
          (hV.inter hΩ) (hUs.continuousOn.mono inter_subset_right) hGs.continuousOn
      have hFG : F =ᶠ[𝓝 x] G := by
        filter_upwards [hV.mem_nhds hxV] with y hy
        by_cases hyΩ : y ∈ Ω
        · exact (indicator_of_mem hyΩ U).trans (hUG ⟨hy, hyΩ⟩)
        · rw [hzero y hyΩ, aoQ y hy hyΩ]
      exact (hGc.continuousAt (hV.mem_nhds hxV)).congr_of_eventuallyEq hFG
    · have avB : F =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
        exact hzero y (fun hyΩ => hy (subset_closure hyΩ))
      exact continuousAt_const.congr_of_eventuallyEq avB
  refine ⟨F, afe, hUs.congr ?_,
    hc.of_isClosed_subset isClosed_closure hs, hs, ?_, hzero⟩
  · intro x hx
    exact indicator_of_mem hx U
  · filter_upwards [ae_restrict_mem hΩ.measurableSet, bKY] with x hx hxeq
    exact (indicator_of_mem hx U).trans hxeq
theorem tnV (D : aO g)
    (S : Poincare.Manifold.auB n Ω) (k : ℕ) (t : ℝ) (ht : 0 < t)
    (f : Lp ℝ 2 (g.e6.restrict Ω)) :
    ∃ F : M → ℝ, Qt F ∧ Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ F Ω ∧
      Qm F ∧ tsupport F ⊆ closure Ω ∧
      F =ᵐ[g.e6.restrict Ω]
        (toL2 D Ω (crS D Ω (Nat.pos_of_ne_zero (NeZero.ne n))
          S.isOpen S.isCompact_closure k t f) : M → ℝ) ∧
      ∀ x : M, x ∉ Ω → F x = 0 := by
  apply tnU S.isOpen S.isCompact_closure
    (toL2 D Ω (crS D Ω (Nat.pos_of_ne_zero (NeZero.ne n))
      S.isOpen S.isCompact_closure k t f))
  intro x hx
  obtain ⟨e, χ, V, hxT, hxV, hV, -, hVs, he, hei, -, -, -, hone, hflat, hreg⟩ :=
    tnP D S ⟨x, hx⟩
  obtain ⟨F, hFc, hFs, hae, hzero⟩ := hreg k t ht f
  let H : Set (Qa ℝ (Fin n)) := {z | 0 < z 0}
  have hH : IsOpen H := Poincare.Analysis.Sobolev.aPG.ayw
  have hVs' : V ⊆ e.source := subset_closure.trans hVs
  have hVt : e '' V ⊆ e.target := by
    rintro _ ⟨z, hz, rfl⟩
    exact e.map_source (hVs' hz)
  have himage : e '' V ∩ Ω = e '' (V ∩ H) := by
    ext y
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hzΩ⟩
      exact ⟨z, ⟨hz, (hflat z (hVs' hz)).mp hzΩ⟩, rfl⟩
    · rintro ⟨z, ⟨hz, hzH⟩, rfl⟩
      exact ⟨⟨z, hz, rfl⟩, (hflat z (hVs' hz)).mpr hzH⟩
  have apV : F =ᵐ[volume.restrict (V ∩ H)] fun z =>
      toL2 D Ω (crS D Ω (Nat.pos_of_ne_zero (NeZero.ne n))
        S.isOpen S.isCompact_closure k t f) (e z) := by
    filter_upwards [hae, ae_restrict_mem (hV.inter hH).measurableSet] with z hz hzV
    rw [b9z e _ (hVs' hzV.1), hone z hzV.1, one_mul] at hz
    exact hz.symm
  refine ⟨e '' V, e.isOpen_image_of_subset_source hV hVs',
    ⟨e.symm x, hxV, e.right_inv hxT⟩, fun y => F (e.symm y),
    hFc.comp_continuousOn (e.symm.continuousOn.mono hVt), ?_, ?_, ?_⟩
  · rw [himage]
    apply hFs.contMDiffOn.comp (hei.mono ((image_mono inter_subset_left).trans hVt))
    rintro y ⟨z, hz, rfl⟩
    simpa only [mem_preimage, e.left_inv (hVs' hz.1)] using hz
  · rw [himage]
    exact g.kKJ e he hei (hV.inter hH)
      (inter_subset_left.trans hVs') apV
  · rintro y ⟨z, hz, rfl⟩ hyΩ
    dsimp only
    rw [e.left_inv (hVs' hz)]
    apply hzero
    exact not_lt.mp (fun h => hyΩ ((hflat z (hVs' hz)).mpr h))
end PoincareMT.aO.Dirichlet.Boundary
end
end
section
open Set Filter
open scoped Manifold ContDiff Topology Bundle ENNReal
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [PreconnectedSpace M]
lemma jmT (g : RiemannianMetric n M) (hc : mC g)
    (O x y : M) {R : ℝ}
    (hx : (g.edist O x).toReal ≤ R) (hy : (g.edist O y).toReal ≤ R) :
    ∃ γ : ℝ → M, Qf 𝓘(ℝ, ℝ) (𝓡 n) 1 γ (Icc 0 1) ∧
      γ 0 = x ∧ γ 1 = y ∧
      (∀ s ∈ Icc (0 : ℝ) 1, (g.edist O (γ s)).toReal ≤ 3 * R) ∧
      (∀ s ∈ Icc (0 : ℝ) 1,
        g.inner (γ s) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1) = (g.edist x y).toReal ^ 2) := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qr (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  let L := (g.edist x y).toReal
  have hcompact : Qi (closure (g.ball x (L + 1))) := by
    apply (g.aEl hc x (L + 1)).of_isClosed_subset
      isClosed_closure
    apply closure_minimal (fun z (h : g.edist x z < ENNReal.ofReal (L + 1)) => h.le)
    exact isClosed_le (continuous_const.edist continuous_id) continuous_const
  have hL : 0 < L + 1 := by dsimp [L]; positivity
  have hxy : y ∈ g.ball x (L + 1) := by
    change g.edist x y < ENNReal.ofReal (L + 1)
    rw [← ENNReal.ofReal_toReal (g.edist_ne_top x y)]
    exact (ENNReal.ofReal_lt_ofReal_iff hL).mpr (by dsimp [L]; linarith)
  obtain ⟨ε, hε, γ, hγ, hγ0, hγ1, hmin⟩ :=
    g.cro x y hL hcompact hxy
  have hI : Icc (0 : ℝ) 1 ⊆ Ioo (-ε) (1 + ε) := by
    intro s hs
    constructor <;> linarith [hs.1, hs.2]
  have h0 := hI (show (0 : ℝ) ∈ Icc 0 1 by simp)
  obtain ⟨C, hC⟩ := hγ.bxo (by linarith)
  have hv := (hγ.aQV h0 x (by
    simpa only [hγ0] using mem_extChartAt_source x)).1
  have hC0 : g.cV x (deriv (fun s => extChartAt (𝓡 n) x (γ s)) 0) = C := by
    simpa only [bHH, cV] using
      (hγ.bVJ h0 hγ0 hv).symm.trans (hC 0 h0)
  have hCL : (C : ℝ) = L := by
    have h := hγ.bxn hε hγ0 hv hmin
    rw [hC0] at h
    simpa only [ENNReal.toReal_ofReal (show 0 ≤ (C : ℝ) from C.2)] using
      congrArg ENNReal.toReal h
  refine ⟨γ, hγ.contMDiffOn.mono hI, hγ0, hγ1, ?_, ?_⟩
  · intro s hs
    have hxs := congrArg ENNReal.toReal (hmin 0 (by simp) s hs)
    rw [hγ0, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
      zero_sub, abs_neg, abs_of_nonneg hs.1] at hxs
    have tk5 : L ≤ 2 * R := by
      have htri := g.toReal_edist_triangle x O y
      have hsym : g.edist x O = g.edist O x := edist_comm x O
      rw [hsym] at htri
      dsimp [L]
      linarith
    have htri := g.toReal_edist_triangle O x (γ s)
    rw [hxs] at htri
    have hLs : s * L ≤ L := mul_le_of_le_one_left ENNReal.toReal_nonneg hs.2
    dsimp only [L] at hLs tk5
    linarith
  · intro s hs
    have hB9 : 0 ≤ g.inner (γ s) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1) := by
      change 0 ≤ inner ℝ (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1)
      exact real_inner_self_nonneg
    have hh := hC s (hI hs)
    rw [hCL] at hh
    have hsq := congrArg (fun r : ℝ => r ^ 2) hh
    rw [cV, Real.sq_sqrt hB9] at hsq
    exact hsq
end PoincareMT.RiemannianMetric
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
namespace PoincareMT.RiemannianMetric
variable {M : Type*} [Qb M] [T3Space M]
  [Qd (Qa ℝ (Fin 1)) M] [Qe (𝓡 1) ∞ M]
private theorem tjx (g : RiemannianMetric 1 M)
    (hc : mC g) (p : M) (v : Qa ℝ (Fin 1)) (t : ℝ) :
    ∃ S : Set ℝ, IsOpen S ∧ Convex ℝ S ∧ 0 ∈ S ∧ t ∈ S ∧
      ∃ γ : ℝ → M, g.og γ S ∧ γ 0 = p ∧
        Ql (fun r => extChartAt (𝓡 1) p (γ r)) v 0 := by
  by_cases ht : t = 0
  · subst t
    obtain ⟨δ, hδ, _, γ, hγ, hp, hv⟩ := g.enw p v
    have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
    exact ⟨Ioo (-δ) δ, isOpen_Ioo, convex_Ioo _ _, h0, h0, γ, hγ, hp, hv⟩
  let speed := Real.sqrt (g.c7 (extChartAt (𝓡 1) p).symm
    (extChartAt (𝓡 1) p p) (t • v) (t • v))
  have oM : 0 ≤ speed := Real.sqrt_nonneg _
  let : Bundle.RiemannianBundle (Qc (𝓡 1) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qr (Qa ℝ (Fin 1))
      (Qc (𝓡 1) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 1) M
  have hcompact : Qi (closure (g.ball p (speed + 1))) := by
    apply (g.aEl hc p (speed + 1)).of_isClosed_subset
      isClosed_closure
    apply closure_minimal (fun q (h : g.edist p q < ENNReal.ofReal (speed + 1)) => h.le)
    exact isClosed_le (continuous_const.edist continuous_id) continuous_const
  obtain ⟨ε, hε, γ, hγ, hp, hv, _⟩ :=
    g.hg6 p
      (show 0 < speed + 1 by linarith) hcompact (t • v) (by dsimp [speed]; linarith)
  let S := (fun r : ℝ => t⁻¹ * r) ⁻¹' Ioo (-ε) (1 + ε)
  have hS : IsOpen S := isOpen_Ioo.preimage (by fun_prop)
  have hconv : Convex ℝ S := (convex_Ioo (-ε) (1 + ε)).smul_preimage t⁻¹
  have h0 : (0 : ℝ) ∈ S := by dsimp [S]; constructor <;> linarith
  have htS : t ∈ S := by
    change t⁻¹ * t ∈ Ioo (-ε) (1 + ε)
    rw [inv_mul_cancel₀ ht]
    constructor <;> linarith
  refine ⟨S, hS, hconv, h0, htS, (fun r => γ (t⁻¹ * r)), hγ.comp_mul t⁻¹,
    by simpa using hp, ?_⟩
  have hv' : Ql (fun r => extChartAt (𝓡 1) p (γ r)) (t • v) (t⁻¹ * 0) := by
    simpa using hv
  simpa only [Function.comp_def, id_eq, mul_one, smul_smul, inv_mul_cancel₀ ht, one_smul]
    using hv'.scomp 0 ((hasDerivAt_id (0 : ℝ)).const_mul t⁻¹)
theorem nL5 (g : RiemannianMetric 1 M)
    (hc : mC g) (p : M) (v : Qa ℝ (Fin 1)) :
    ∃ γ : ℝ → M, g.og γ univ ∧ γ 0 = p ∧
      Ql (fun t => extChartAt (𝓡 1) p (γ t)) v 0 := by
  classical
  choose S hSo hSc hS0 hSt f hfg hf0 hfd using tjx g hc p v
  have lV (a b : ℝ) : EqOn (f a) (f b) (S a ∩ S b) := by
    have hfa : g.og (f a) (S a ∩ S b) := fun t ht => hfg a t ht.1
    have hfb : g.og (f b) (S a ∩ S b) := fun t ht => hfg b t ht.2
    have heq := hfa.b4f hfb ((hSc a).inter (hSc b)).isPreconnected
      ⟨hS0 a, hS0 b⟩ p (by rw [hf0]; exact mem_extChartAt_source p)
      ((hf0 a).trans (hf0 b).symm) ((hfd a).deriv.trans (hfd b).deriv.symm)
    exact fun t ht => (heq t ht).self_of_nhds
  let Γ : ℝ → M := fun t => f t t
  have acP (t : ℝ) : Γ =ᶠ[𝓝 t] f t := by
    filter_upwards [(hSo t).mem_nhds (hSt t)] with u hu
    exact lV u t ⟨hSt u, hu⟩
  refine ⟨Γ, ?_, hf0 0, (hfd 0).congr_of_eventuallyEq
    ((acP 0).fun_comp (extChartAt (𝓡 1) p))⟩
  intro t _
  obtain ⟨q, a, w, hlocal⟩ := hfg t t (hSt t)
  refine ⟨q, a, w, ?_⟩
  filter_upwards [hlocal, acP t] with u hu heq
  exact ⟨heq.trans hu.1, hu.2⟩
theorem jd6 [PreconnectedSpace M]
    (g : RiemannianMetric 1 M) (hc : mC g)
    {γ : ℝ → M} (hγ : g.og γ univ) {p : M} (hp : γ 0 = p)
    {v : Qa ℝ (Fin 1)} (hv0 : v ≠ 0)
    (hv : Ql (fun t => extChartAt (𝓡 1) p (γ t)) v 0) :
    Function.Surjective γ := by
  intro q
  let R := (g.edist p q).toReal + 1
  have hR : 0 < R := by dsimp [R]; positivity
  let : Bundle.RiemannianBundle (Qc (𝓡 1) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qr (Qa ℝ (Fin 1))
      (Qc (𝓡 1) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 1) M
  have hcompact : Qi (closure (g.ball p R)) := by
    apply (g.aEl hc p R).of_isClosed_subset
      isClosed_closure
    apply closure_minimal (fun z (h : g.edist p z < ENNReal.ofReal R) => h.le)
    exact isClosed_le (continuous_const.edist continuous_id) continuous_const
  have hq : q ∈ g.ball p R := by
    change g.edist p q < ENNReal.ofReal R
    rw [← ENNReal.ofReal_toReal (g.edist_ne_top p q)]
    exact ENNReal.ofReal_lt_ofReal_iff hR |>.mpr (by dsimp [R]; linarith)
  obtain ⟨ε, hε, η, hη, hη0, hη1, _⟩ :=
    g.cro p q hR hcompact hq
  have h0 : (0 : ℝ) ∈ Ioo (-ε) (1 + ε) := by constructor <;> linarith
  have h1 : (1 : ℝ) ∈ Ioo (-ε) (1 + ε) := by constructor <;> linarith
  have hηd := (hη.aQV h0 p
    (by rw [hη0]; exact mem_extChartAt_source p)).1
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one
    (finrank_euclideanSpace_fin : Module.finrank ℝ (Qa ℝ (Fin 1)) = 1)
    hv0 (deriv (fun t => extChartAt (𝓡 1) p (η t)) 0)
  have abK : g.og (fun t => γ (c * t)) (Ioo (-ε) (1 + ε)) :=
    fun t _ => hγ.comp_mul c t (mem_univ _)
  have kSJ : Ql (fun t => extChartAt (𝓡 1) p (γ (c * t)))
      (c • v) 0 := by
    have hv' : Ql (fun t => extChartAt (𝓡 1) p (γ t)) v (c * 0) := by
      simpa only [mul_zero] using hv
    simpa only [Function.comp_def, mul_one] using
      hv'.scomp 0 ((hasDerivAt_id (0 : ℝ)).const_mul c)
  have heq := abK.b4f hη (convex_Ioo _ _).isPreconnected
    h0 p (by simpa only [mul_zero, hp] using mem_extChartAt_source (I := 𝓡 1) p)
    (by simpa only [mul_zero, hp] using hη0.symm)
    (kSJ.deriv.trans hc)
  refine ⟨c, ?_⟩
  calc
    γ c = η 1 := by simpa only [mul_one] using (heq 1 h1).self_of_nhds
    _ = q := hη1
theorem jd7 {g : RiemannianMetric 1 M}
    {γ : ℝ → M} (hγ : g.og γ univ) :
    Qo 𝓘(ℝ, ℝ) (𝓡 1) ∞ γ := by
  intro t
  let p := γ t
  let v := deriv (fun u => extChartAt (𝓡 1) p (γ u)) t
  obtain ⟨V, δ, Φ, hV, hz, _, hδ, hΦ, oC, an1⟩ :=
    g.gn7 p v
  let z := (extChartAt (𝓡 1) p p, v)
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
  have heq := hγ.jjB (convex_univ : Convex ℝ (univ : Set ℝ)) p hδ
    (fun u hu => ⟨(an1 z hz u hu).1, (an1 z hz u hu).2.1⟩)
    (a := t) (b := t) (mem_univ t) (mem_univ t) (mem_extChartAt_source p)
    (oC z hz) (by simpa only [sub_self] using h0)
  have yA : Qh ℝ ∞ (fun u : ℝ => Φ (z, u - t)) t := by
    have hΦ0 : Qh ℝ ∞ Φ (z, t - t) :=
      hΦ.contDiffAt ((hV.prod isOpen_Ioo).mem_nhds (by
        simpa only [sub_self] using
          (show (z, (0 : ℝ)) ∈ V ×ˢ Ioo (-δ) δ from ⟨hz, h0⟩)))
    have htime : Qh ℝ ∞ (fun u : ℝ => (z, u - t)) t :=
      contDiffAt_const.prodMk (contDiffAt_id.sub contDiffAt_const)
    simpa only [Function.comp_def] using hΦ0.comp t htime
  have htarget : (Φ (z, t - t)).1 ∈ (extChartAt (𝓡 1) p).target := by
    simpa only [sub_self] using (an1 z hz 0 h0).1
  have hsmooth := ((contMDiffOn_extChartAt_symm (I := 𝓡 1) (n := ∞) p).contMDiffAt
    ((isOpen_extChartAt_target (I := 𝓡 1) p).mem_nhds htarget)).comp t
      (contMDiffAt_iff_contDiffAt.mpr yA.fst)
  exact hsmooth.congr_of_eventuallyEq heq
end PoincareMT.RiemannianMetric
end
section
set_option backward.isDefEq.respectTransparency true
namespace PoincareMT
noncomputable def cez (z : aW) : ℝ :=
  Complex.arg (Complex.orthonormalBasisOneI.repr.symm z)
theorem fDG (z : aW) :
    ‖z‖ • Proofs.lT.lO (cez z) = z := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  apply e.injective
  rw [e.map_smul]
  have he (t : ℝ) : e (Proofs.lT.lO t) = (Circle.exp t : ℂ) :=
    congrArg Subtype.val (c7A t)
  rw [he, Circle.coe_exp]
  change (‖z‖ : ℂ) * Complex.exp ((e z).arg * Complex.I) = e z
  rw [← e.norm_map z, Complex.norm_mul_exp_arg_mul_I]
theorem g8p {z : aW} (hz : z ≠ 0) :
    ∃ theta : aW → ℝ, Qh ℝ 1 theta z ∧
      ∀ w : aW, ‖w‖ • Proofs.lT.lO (theta w) = w := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  have hez : e z ≠ 0 := fun h => hz (e.injective (h.trans e.map_zero.symm))
  obtain ⟨theta, lX, aA8⟩ := q6.sHb hez
  refine ⟨theta ∘ e, lX.comp z e.toContinuousLinearEquiv.contDiff.contDiffAt, ?_⟩
  intro w
  apply e.injective
  rw [e.map_smul]
  have he (t : ℝ) : e (Proofs.lT.lO t) = (Circle.exp t : ℂ) :=
    congrArg Subtype.val (c7A t)
  rw [he, Circle.coe_exp]
  change (‖w‖ : ℂ) * Complex.exp (theta (e w) * Complex.I) = e w
  rw [← e.norm_map w]
  exact aA8 (e w)
theorem kKa {E : Type*} {f : ℝ → E}
    (hf : Function.Periodic f acA) {s t : ℝ}
    (hst : Proofs.lT.lO s = Proofs.lT.lO t) : f s = f t := by
  have heq : Circle.exp s = Circle.exp t := by
    rw [← c7A s,
      ← c7A t]
    congr 1
    exact Subtype.ext hst
  obtain ⟨n, rfl⟩ := Circle.exp_eq_exp.mp heq
  exact hf.int_mul n t
end PoincareMT
end
section
open Set Metric Filter
open scoped Manifold ContDiff Topology Pointwise
universe u
namespace PoincareMT
theorem sG7
    {M : Type u} [Qb M] [T2Space M] [SecondCountableTopology M]
    [Qd lQ M] [Qe (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) {γ : yW (M := M)}
    (D : aok g γ) (H : aW → M)
    {rho r : ℝ} (jD : 0 < rho) (hr : rho < r)
    (hmatch : ∀ z : aW, ‖z‖ = rho → D.map (rho⁻¹ • z) = H z)
    (hH : ∀ z : aW, rho ≤ ‖z‖ → Qp (𝓡 2) (𝓡 3) 1 H z) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ n7 ∩ {z | r ≤ ‖z‖},
      ∀ y ∈ n7 ∩ {z | r ≤ ‖z‖},
        g.edist (H x) (H y) ≤ ENNReal.ofReal L * ENNReal.ofReal ‖x - y‖ := by
  classical
  let F := (closedBall (0 : aW) rho).piecewise (fun z => D.map (rho⁻¹ • z)) H
  have hin : MapsTo (fun z : aW => rho⁻¹ • z) (closedBall 0 rho) n7 := by
    intro z hz
    rw [← kKc jD]
    exact smul_mem_smul_set hz
  have hinner : Qn (fun z : aW => D.map (rho⁻¹ • z))
      (closure (closedBall 0 rho)) := by
    rw [isClosed_closedBall.closure_eq]
    exact D.b4t.comp
      (show Continuous (fun z : aW => rho⁻¹ • z) from
        continuous_id.const_smul rho⁻¹).continuousOn hin
  have o9 : closure (closedBall (0 : aW) rho)ᶜ ⊆ {z | rho ≤ ‖z‖} := by
    apply closure_minimal _ (isClosed_le continuous_const continuous_norm)
    intro z hz
    exact (show rho < ‖z‖ from by
      simpa only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] using hz).le
  have hF : Qt F := continuous_piecewise
    (fun z hz => hmatch z (by
      simpa only [mem_sphere, dist_zero_right] using frontier_closedBall_subset_sphere hz))
    hinner (fun z hz => (hH z (o9 hz)).continuousAt.continuousWithinAt)
  have heq {z : aW} (hz : rho < ‖z‖) : F =ᶠ[𝓝 z] H := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw
    exact piecewise_eq_of_notMem _ _ _ (by
      simpa only [mem_closedBall, dist_zero_right, not_le] using hw)
  obtain ⟨L, hL, zO⟩ := sHa g hF hr
    (fun z hz => (hH z hz.le).congr_of_eventuallyEq (heq hz))
  refine ⟨L, hL, ?_⟩
  intro x hx y hy
  have hxH : F x = H x := (heq (hr.trans_le hx.2)).eq_of_nhds
  have hyH : F y = H y := (heq (hr.trans_le hy.2)).eq_of_nhds
  simpa only [hxH, hyH] using zO x hx y hy
end PoincareMT
end
section
open Set Bundle
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qd lQ M] [Qe (𝓡 3) ∞ M]
omit [Qe (𝓡 3) ∞ M] in
theorem sHl (C : ℝ × (M × M) → M)
    (x : ℝ × (M × M)) (v : Qc (𝓡 3) x.2.2)
    (hC : Qu (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) C
      (x.1, x.2.2, x.2.1)) :
    mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3)
      (fun y => C (y.1, y.2.2, y.2.1)) x (0, 0, v) =
    mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) C
      (x.1, x.2.2, x.2.1) (0, v, 0) := by
  have hs : Qu ((𝓡 3).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3))
      Prod.swap x.2 := mdifferentiableAt_snd.prodMk mdifferentiableAt_fst
  have hi : Qu (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3)))
      (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (Prod.map id Prod.swap) x :=
    mdifferentiableAt_id.prodMap hs
  have hc := mfderiv_comp_apply x hC hi (0, 0, v)
  erw [mfderiv_prodMap mdifferentiableAt_id hs,
    mfderiv_prodMk mdifferentiableAt_snd mdifferentiableAt_fst,
    mfderiv_id, mfderiv_snd, mfderiv_fst] at hc
  exact hc
theorem sGP [T2Space M]
    (g : RiemannianMetric 3 M) (hcompact : Qi (univ : Set M))
    (C : ℝ × (M × M) → M) {L : Set (M × M)} (hL : Qi L)
    (hC : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ L,
      Qp (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) 1 C x) :
    ∃ B : ℝ, 0 ≤ B ∧
      (∀ x ∈ Icc (0 : ℝ) 1 ×ˢ L, ∀ v : Qc (𝓡 3) x.2.1,
        g.cV (C x)
          (mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) C x (0, v, 0)) ≤
            B * g.cV x.2.1 v) ∧
      (∀ x ∈ Icc (0 : ℝ) 1 ×ˢ L, ∀ v : Qc (𝓡 3) x.2.2,
        g.cV (C x)
          (mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) C x (0, 0, v)) ≤
            B * g.cV x.2.2 v) := by
  let C' := fun y : ℝ × (M × M) => C (y.1, y.2.2, y.2.1)
  have hswap : Qo (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3)))
      (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) 1
      (fun y : ℝ × (M × M) => (y.1, y.2.2, y.2.1)) :=
    contMDiff_fst.prodMk (contMDiff_snd.snd.prodMk contMDiff_snd.fst)
  have hC' : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (Prod.swap '' L),
      Qp (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) 1 C' x := by
    intro x hx
    have hpair : (x.2.2, x.2.1) ∈ L := by
      obtain ⟨p, hp, heq⟩ := hx.2
      simpa only [← heq, Prod.swap_prod_mk, Prod.fst_swap, Prod.snd_swap] using hp
    exact (hC (x.1, x.2.2, x.2.1) ⟨hx.1, hpair⟩).comp x hswap.contMDiffAt
  obtain ⟨_, Bq, _, hBq, _, hq⟩ :=
    Proofs.lT.jgB g hcompact C hL hC
  obtain ⟨_, Bp, _, hBp, _, hp⟩ :=
    Proofs.lT.jgB g hcompact C'
      (hL.image continuous_swap) hC'
  refine ⟨max Bp Bq, hBp.trans (le_max_left _ _), ?_, ?_⟩
  · intro x hx v
    have h := hp (x.1, x.2.2, x.2.1) ⟨hx.1, mem_image_of_mem Prod.swap hx.2⟩ v
    rw [show C' = (fun y => C (y.1, y.2.2, y.2.1)) from rfl,
      sHl C _ v
        ((hC x hx).mdifferentiableAt one_ne_zero)] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.sqrt_nonneg _))
  · intro x hx v
    exact (hq x hx v).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.sqrt_nonneg _))
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
open Set Metric
open scoped Manifold ContDiff
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qd lQ M] [Qe (𝓡 3) ∞ M]
  [T2Space M] [SecondCountableTopology M]
theorem sHi (γ : yW (M := M))
    (aag : a9Q γ) :
    ∃ F : aW → M, Qo (𝓡 2) (𝓡 3) 1 F ∧
      ∀ z : q9, F z.val = γ z := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace lQ M
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 3) M
  let : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  obtain ⟨e, he, fq, l7⟩ := sF7 γ aag
  obtain ⟨F, hF, hEq⟩ := q6.nRU (F := lQ)
    (⟨e, he⟩ : C(aW, M))
    (isCompact_closedBall (0 : aW) (1 / 2 : ℝ))
    (isOpen_ball (x := (0 : aW)) (ε := (3 / 4 : ℝ)))
    (show closedBall (0 : aW) (1 / 2 : ℝ) ⊆ ball 0 (3 / 4 : ℝ) from by
      intro z hz
      rw [mem_closedBall, dist_zero_right] at hz
      rw [mem_ball, dist_zero_right]
      linarith)
    (by
      intro z hz
      apply l7 z
      simpa only [mem_closedBall, dist_zero_right, not_le] using hz)
  refine ⟨F, hF, ?_⟩
  intro z
  have hz : z.val ∈ (ball (0 : aW) (3 / 4 : ℝ))ᶜ := by
    simp only [mem_compl_iff, mem_ball, dist_zero_right, z.property]
    norm_num
  exact (hEq hz).trans (fq z)
theorem jgF (g : RiemannianMetric 3 M)
    (γ : yW (M := M)) (aag : a9Q γ) :
    Nonempty (aok g γ) := by
  obtain ⟨F, hF, fq⟩ := sHi γ aag
  exact ⟨Proofs.lT.jgv g γ F hF fq⟩
theorem kJ2 (g : RiemannianMetric 3 M)
    (γ : yW (M := M)) (aag : a9Q γ) :
    Nonempty (fDC g γ) := by
  obtain ⟨D⟩ := jgF g γ aag
  exact ⟨sFT g γ D⟩
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
open Set
namespace PoincareMT
noncomputable def aPu : aW ≃ₗᵢ[ℝ] aW :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun i : Fin 2 =>
    if i = 0 then LinearIsometryEquiv.refl ℝ ℝ else LinearIsometryEquiv.neg ℝ)
theorem cOz (z : aW) (i : Fin 2) :
    aPu z i = if i = 0 then z i else -z i := by
  fin_cases i <;> simp [aPu]
theorem nRS : Function.Involutive aPu := by
  intro z
  ext i
  simp only [cOz]
  split_ifs <;> simp
theorem sG5 (t : ℝ) :
    aPu (Proofs.lT.lO t) = Proofs.lT.lO (-t) := by
  ext i
  fin_cases i <;> simp [cOz, Proofs.lT.lO]
theorem nRH :
    aPu (EuclideanSpace.basisFun (Fin 2) ℝ 0) =
      EuclideanSpace.basisFun (Fin 2) ℝ 0 := by
  ext i
  fin_cases i <;> simp [cOz, EuclideanSpace.basisFun_apply]
theorem nRI :
    aPu (EuclideanSpace.basisFun (Fin 2) ℝ 1) =
      -EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
  ext i
  fin_cases i <;> simp [cOz, EuclideanSpace.basisFun_apply]
theorem jgG :
    aPu ⁻¹' n7 = n7 := by
  ext z
  simp only [mem_preimage, n7, Metric.mem_closedBall, dist_zero_right,
    aPu.norm_map]
noncomputable def jgI : b4v where
  map z := ⟨aPu z.val, (aPu.norm_map z.val).trans z.property⟩
  inverse z := ⟨aPu z.val, (aPu.norm_map z.val).trans z.property⟩
  tA z := Subtype.ext (nRS z.val)
  z7 z := Subtype.ext (nRS z.val)
  continuous_map := by
    apply Continuous.subtype_mk
    exact aPu.continuous.comp continuous_subtype_val
  bp3 := by
    apply Continuous.subtype_mk
    exact aPu.continuous.comp continuous_subtype_val
end PoincareMT
end
section
noncomputable section
open Set Filter Function TopologicalSpace
open Poincare.Geometry.Manifold.aEk
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.RiemannianMetric
private theorem hc5
    {n : ℕ} {M : Type*} [Qb M] [T3Space M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (hc : mC g)
    (p : M) {r : ℝ} (hr : 0 < r) (x y : M)
    (hx : x ∈ g.ball p r) (hy : y ∈ g.ball p r) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ γ : ℝ → M,
      g.og γ (Ioo (-ε) (1 + ε)) ∧ γ 0 = x ∧ γ 1 = y ∧
      (g.edist x y).toReal ≤ 2 * r ∧ g.edist x y ≠ ⊤ ∧
      ∀ s ∈ Icc (0 : ℝ) 1,
        g.edist p (γ s) ≤ ENNReal.ofReal (3 * r) ∧
        g.cV (γ s) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1) =
          (g.edist x y).toReal := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qr (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  have hxy : g.edist x y ≤ ENNReal.ofReal (2*r) := by
    calc
      _ ≤ g.edist x p + g.edist p y := edist_triangle x p y
      _ ≤ ENNReal.ofReal r + ENNReal.ofReal r := by
        exact add_le_add (by rw [show g.edist x p = g.edist p x from edist_comm x p]; exact hx.le) hy.le
      _ = ENNReal.ofReal (2*r) := by rw [← ENNReal.ofReal_add hr.le (by positivity)]; congr 1; ring
  have hfin : g.edist x y ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hxy
  have hlen : (g.edist x y).toReal ≤ 2*r :=
    (ENNReal.toReal_le_toReal hfin ENNReal.ofReal_ne_top).mpr hxy |>.trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hcompact : Qi (closure (g.ball x (4*r))) :=
    (g.aEl hc x (4*r)).of_isClosed_subset
      isClosed_closure (closure_minimal (fun z hz => (show g.edist x z < ENNReal.ofReal (4*r) from hz).le)
        (isClosed_le (continuous_const.edist continuous_id) continuous_const))
  obtain ⟨ε,hε,γ,hγ,hγ0,hγ1,hmin⟩ :=
    g.cro x y (by positivity : 0 < 4*r)
      hcompact (hxy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr
        (by linarith)))
  have hI : Icc (0:ℝ) 1 ⊆ Ioo (-ε) (1+ε) := by
    intro s hs
    constructor <;> linarith [hs.1,hs.2]
  have h0 := hI (show (0:ℝ) ∈ Icc 0 1 by simp)
  obtain ⟨C,hC⟩ := hγ.bxo (by linarith)
  have hv := (hγ.aQV h0 x (by
    simpa only [hγ0] using mem_extChartAt_source x)).1
  have hC0 : g.cV x (deriv (fun s => extChartAt (𝓡 n) x (γ s)) 0) = C := by
    simpa only [RiemannianMetric.bHH, RiemannianMetric.cV] using
      (hγ.bVJ h0 hγ0 hv).symm.trans (hC 0 h0)
  have hCd : (C:ℝ) = (g.edist x y).toReal := by
    have he := hγ.bxn hε hγ0 hv hmin
    rw [hC0] at he
    simpa only [ENNReal.toReal_ofReal C.coe_nonneg] using congrArg ENNReal.toReal he
  refine ⟨ε,hε,γ,hγ,hγ0,hγ1,hlen,hfin,fun s hs => ⟨?_,(hC s (hI hs)).trans hCd⟩⟩
  have hxs : g.edist x (γ s) ≤ g.edist x y := by
    have he := hmin 0 (by simp) s hs
    rw [hγ0,zero_sub,abs_neg,abs_of_nonneg hs.1] at he
    rw [he]
    exact mul_le_of_le_one_left' (by exact_mod_cast hs.2)
  calc
    _ ≤ g.edist p x + g.edist x (γ s) := edist_triangle p x (γ s)
    _ ≤ ENNReal.ofReal r + ENNReal.ofReal (2*r) := add_le_add hx.le (hxs.trans hxy)
    _ = ENNReal.ofReal (3*r) := by rw [← ENNReal.ofReal_add hr.le (by positivity)]; congr 1; ring
theorem svH
    {n : ℕ} {M : Type*} [TopologicalSpace M] [T3Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (hc : mC g) {f : M → Fin 0 → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, Fin 0 → ℝ) ∞ f)
    (U : Opens M)
    (hreg : ∀ x ∈ U, Surjective (mfderiv (𝓡 n) 𝓘(ℝ, Fin 0 → ℝ) f x))
    (c : Fin 0 → ℝ) (p : M) {r : ℝ} (hr : 0 < r)
    (hball : ∀ z, g.edist p z ≤ ENNReal.ofReal (3 * r) → z ∈ U) :
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n + 0) :=
      ⟨by simp⟩
    letI := ajb (m := n) hf U hreg c
    letI := akU (m := n) hf U hreg c
    let incl := abe f U c
    let gL := g.aoz (m := n) (k := 0) hf U hreg c
    ∀ x y : afj f U c, incl x ∈ g.ball p r → incl y ∈ g.ball p r →
      gL.edist x y = g.edist (incl x) (incl y) := by
  classical
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n + 0) := ⟨by simp⟩
  let := ajb (m := n) hf U hreg c
  let := akU (m := n) hf U hreg c
  let incl := abe f U c
  let gL := g.aoz (m := n) (k := 0) hf U hreg c
  dsimp only
  intro x y hx hy
  have hincl := aF1 (m := n) hf U hreg c
  have hnorm (z : afj f U c) (v : TangentSpace (𝓡 n) z) :
      gL.cV z v = g.cV (incl z) (mfderiv (𝓡 n) (𝓡 n) incl z v) :=
    g.je5 (m := n) (k := 0) hf U hreg c z v
  apply le_antisymm
  · obtain ⟨ε,hε,γ,hγ,hγ0,hγ1,_,hfin,hbounds⟩ := hc5 g hc p hr
      (incl x) (incl y) hx hy
    let I := Ioo (-ε) (1 + ε)
    have aFm : ContMDiffOn 𝓘(ℝ,ℝ) (𝓡 n) ∞ γ I := fun s hs =>
      (PoincareMT.Conjugate.Realization.aVh hγ hs).contMDiffWithinAt
    let J := I ∩ γ ⁻¹' (U : Set M)
    have hJo : IsOpen J := aFm.continuousOn.isOpen_inter_preimage isOpen_Ioo U.isOpen
    have hsub : Icc (0 : ℝ) 1 ⊆ J := by
      intro s hs
      refine ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, hball _ (hbounds s hs).1⟩
    let Γ : ℝ → afj f U c := fun s =>
      if hs : s ∈ J then ⟨⟨γ s, hs.2⟩, Subsingleton.elim _ _⟩ else x
    have heq (s : ℝ) (hs : s ∈ J) : incl (Γ s) = γ s := by
      simp only [Γ, dif_pos hs, incl, abe]
    have sXn : ContMDiffOn 𝓘(ℝ,ℝ) (𝓡 n) ∞ (incl ∘ Γ) J :=
      (aFm.mono inter_subset_left).congr heq
    have hΓ : ContMDiffOn 𝓘(ℝ,ℝ) (𝓡 n) ∞ Γ J :=
      (nMj (m := n) hf c U hreg Γ hJo).mpr sXn
    have oM (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
        gL.cV (Γ s) (mfderiv 𝓘(ℝ,ℝ) (𝓡 n) Γ s 1) =
          (g.edist (incl x) (incl y)).toReal := by
      rw [hnorm]
      have ae3 : incl ∘ Γ =ᶠ[𝓝 s] γ :=
        eventually_nhds_iff.mpr ⟨J,heq,hJo,hsub hs⟩
      have hcomp := mfderiv_comp s
        (hincl.mdifferentiable (by simp) (Γ s))
        ((hΓ.contMDiffAt (hJo.mem_nhds (hsub hs))).mdifferentiableAt (by simp))
      rw [← ContinuousLinearMap.comp_apply, ← hcomp, ae3.mfderiv_eq, heq s (hsub hs)]
      exact (hbounds s hs).2
    have hx0 : Γ 0 = x := by
      apply (b8O f U c).injective
      exact (heq 0 (hsub (by simp))).trans hγ0
    have hy1 : Γ 1 = y := by
      apply (b8O f U c).injective
      exact (heq 1 (hsub (by simp))).trans hγ1
    have hb := gL.em5 hJo hΓ
      (by norm_num : (0 : ℝ) ≤ 1) hsub (fun s hs => (oM s hs).le)
    simpa only [hx0,hy1,sub_zero,mul_one,ENNReal.ofReal_toReal hfin] using hb
  · have hb := gL.d36 g
      (hincl.of_le (by simp)) (C := 1) (by norm_num)
      (fun z v => by rw [← hnorm]; simp) x y
    simpa only [ENNReal.ofReal_one, one_mul] using hb
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set Filter Function
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT.aO
private theorem hc5
    {n : ℕ} {M : Type*} [Qb M] [T3Space M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (hc : mC g)
    (p : M) {r : ℝ} (hr : 0 < r) (x y : M)
    (hx : x ∈ g.ball p r) (hy : y ∈ g.ball p r) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ γ : ℝ → M,
      g.og γ (Ioo (-ε) (1 + ε)) ∧ γ 0 = x ∧ γ 1 = y ∧
      (g.edist x y).toReal ≤ 2 * r ∧ g.edist x y ≠ ⊤ ∧
      ∀ s ∈ Icc (0 : ℝ) 1,
        g.edist p (γ s) ≤ ENNReal.ofReal (3 * r) ∧
        g.cV (γ s) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1) =
          (g.edist x y).toReal := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qr (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  have hxy : g.edist x y ≤ ENNReal.ofReal (2*r) := by
    calc
      _ ≤ g.edist x p + g.edist p y := edist_triangle x p y
      _ ≤ ENNReal.ofReal r + ENNReal.ofReal r := by
        exact add_le_add (by rw [show g.edist x p = g.edist p x from edist_comm x p]; exact hx.le) hy.le
      _ = ENNReal.ofReal (2*r) := by rw [← ENNReal.ofReal_add hr.le (by positivity)]; congr 1; ring
  have hfin : g.edist x y ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hxy
  have hlen : (g.edist x y).toReal ≤ 2*r :=
    (ENNReal.toReal_le_toReal hfin ENNReal.ofReal_ne_top).mpr hxy |>.trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hcompact : Qi (closure (g.ball x (4*r))) :=
    (g.aEl hc x (4*r)).of_isClosed_subset
      isClosed_closure (closure_minimal (fun z hz => (show g.edist x z < ENNReal.ofReal (4*r) from hz).le)
        (isClosed_le (continuous_const.edist continuous_id) continuous_const))
  obtain ⟨ε,hε,γ,hγ,hγ0,hγ1,hmin⟩ :=
    g.cro x y (by positivity : 0 < 4*r)
      hcompact (hxy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr
        (by linarith)))
  have hI : Icc (0:ℝ) 1 ⊆ Ioo (-ε) (1+ε) := by
    intro s hs
    constructor <;> linarith [hs.1,hs.2]
  have h0 := hI (show (0:ℝ) ∈ Icc 0 1 by simp)
  obtain ⟨C,hC⟩ := hγ.bxo (by linarith)
  have hv := (hγ.aQV h0 x (by
    simpa only [hγ0] using mem_extChartAt_source x)).1
  have hC0 : g.cV x (deriv (fun s => extChartAt (𝓡 n) x (γ s)) 0) = C := by
    simpa only [RiemannianMetric.bHH, RiemannianMetric.cV] using
      (hγ.bVJ h0 hγ0 hv).symm.trans (hC 0 h0)
  have hCd : (C:ℝ) = (g.edist x y).toReal := by
    have he := hγ.bxn hε hγ0 hv hmin
    rw [hC0] at he
    simpa only [ENNReal.toReal_ofReal C.coe_nonneg] using congrArg ENNReal.toReal he
  refine ⟨ε,hε,γ,hγ,hγ0,hγ1,hlen,hfin,fun s hs => ⟨?_,(hC s (hI hs)).trans hCd⟩⟩
  have hxs : g.edist x (γ s) ≤ g.edist x y := by
    have he := hmin 0 (by simp) s hs
    rw [hγ0,zero_sub,abs_neg,abs_of_nonneg hs.1] at he
    rw [he]
    exact mul_le_of_le_one_left' (by exact_mod_cast hs.2)
  calc
    _ ≤ g.edist p x + g.edist x (γ s) := edist_triangle p x (γ s)
    _ ≤ ENNReal.ofReal r + ENNReal.ofReal (2*r) := add_le_add hx.le (hxs.trans hxy)
    _ = ENNReal.ofReal (3*r) := by rw [← ENNReal.ofReal_add hr.le (by positivity)]; congr 1; ring
private theorem kN2
    {n : ℕ} {M : Type*} [Qb M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) {f : M → ℝ}
    (hf : Qo (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) {γ : ℝ → M} {I : Set ℝ}
    (hI : IsOpen I) (hγ : Qf 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ I)
    (hsub : Icc (0:ℝ) 1 ⊆ I) {d : ℝ} (hd : 0 ≤ d)
    (oM : ∀ s ∈ Icc (0:ℝ) 1,
      g.cV (γ s) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1) ≤ d)
    (oR : ∀ s ∈ Icc (0:ℝ) 1, g.cV (γ s) (g.gradient f (γ s)) ≤ 1) :
    ∀ s ∈ Icc (0:ℝ) 1, |f (γ s) - f (γ 0)| ≤ d := by
  have hderiv (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      Ql (fun t => f (γ t))
        (mvfderiv (𝓡 n) f (γ s) (mfderiv 𝓘(ℝ,ℝ) (𝓡 n) γ s 1)) s := by
    have hγd := (hγ.contMDiffAt (hI.mem_nhds (hsub hs))).mdifferentiableAt
      (by simp)
    exact ((hf.mdifferentiable (by simp) (γ s)).hasMFDerivAt.comp s
      hγd.hasMFDerivAt).hasFDerivAt.hasDerivAt
  have hbound (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      ‖mvfderiv (𝓡 n) f (γ s) (mfderiv 𝓘(ℝ,ℝ) (𝓡 n) γ s 1)‖ ≤ d := by
    let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    rw [Real.norm_eq_abs, ← g.aha]
    calc
      _ ≤ g.cV (γ s) (g.gradient f (γ s)) *
          g.cV (γ s) (mfderiv 𝓘(ℝ,ℝ) (𝓡 n) γ s 1) :=
        abs_real_inner_le_norm (g.gradient f (γ s))
          (mfderiv 𝓘(ℝ,ℝ) (𝓡 n) γ s 1)
      _ ≤ 1 * g.cV (γ s) (mfderiv 𝓘(ℝ,ℝ) (𝓡 n) γ s 1) :=
        mul_le_mul_of_nonneg_right (oR s hs) (Real.sqrt_nonneg _)
      _ ≤ d := by simpa only [one_mul] using oM s hs
  intro s hs
  have he := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (hderiv z hz).hasDerivWithinAt) hbound
    (by simp : (0:ℝ) ∈ Icc 0 1) hs
  have he' : |f (γ s) - f (γ 0)| ≤ d * s := by
    simpa only [Real.norm_eq_abs,sub_zero,abs_of_nonneg hs.1] using he
  exact he'.trans (mul_le_of_le_one_right hd hs.2)
end PoincareMT.aO
namespace PoincareMT.aO
private theorem hc7
    {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n+1))) M] [IsManifold (𝓡 (n+1)) ∞ M]
    (g : RiemannianMetric (n+1) M) {f : M → ℝ}
    (hf : ContMDiff (𝓡 (n+1)) 𝓘(ℝ,ℝ) ∞ f) (U : TopologicalSpace.Opens M)
    (hreg : ∀ y ∈ U, mfderiv (𝓡 (n+1)) 𝓘(ℝ,ℝ) f y ≠ 0)
    (t : ℝ) (x : akZ f U t)
    {γ : ℝ → M} {I : Set ℝ} (hI : IsOpen I)
    (hγ : ContMDiffOn 𝓘(ℝ,ℝ) (𝓡 (n+1)) ∞ γ I)
    {Q : M → M} {V : Set M} (hV : IsOpen V)
    (hQ : ContMDiffOn (𝓡 (n+1)) (𝓡 (n+1)) ∞ Q V)
    (oW : ∀ z ∈ V, Q z ∈ U ∧ f (Q z) = t) :
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n+1))) = n+1) :=
      ⟨finrank_euclideanSpace_fin⟩
    letI := ahu hf U hreg n t
    letI := alx hf U hreg n t
    let J := I ∩ γ ⁻¹' V
    ∃ Γ : ℝ → akZ f U t,
      ContMDiffOn 𝓘(ℝ,ℝ) (𝓡 n) ∞ Γ J ∧
      ∀ s ∈ J, aai f U t (Γ s) = Q (γ s) ∧
        (g.arI hf U hreg t).cV (Γ s)
            (mfderiv 𝓘(ℝ,ℝ) (𝓡 n) Γ s 1) =
          g.cV (Q (γ s))
            (mfderiv (𝓡 (n+1)) (𝓡 (n+1)) Q (γ s)
              (mfderiv 𝓘(ℝ,ℝ) (𝓡 (n+1)) γ s 1)) := by
  classical
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n+1))) = n+1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let := ahu hf U hreg n t
  let := alx hf U hreg n t
  let J := I ∩ γ ⁻¹' V
  have hJo : IsOpen J := hγ.continuousOn.isOpen_inter_preimage hI hV
  let Γ : ℝ → akZ f U t := fun s =>
    if hs : s ∈ J then ⟨⟨Q (γ s),(oW _ hs.2).1⟩,(oW _ hs.2).2⟩ else x
  have heq (s : ℝ) (hs : s ∈ J) : aai f U t (Γ s) = Q (γ s) := by
    simp only [Γ,dif_pos hs,aai]
  have aEL : ContMDiffOn 𝓘(ℝ,ℝ) (𝓡 (n+1)) ∞
      (aai f U t ∘ Γ) J :=
    (hQ.comp (hγ.mono inter_subset_left) (fun _ hs => hs.2)).congr heq
  refine ⟨Γ,(kN3 hf n U hreg t Γ hJo).mpr aEL,?_⟩
  intro s hs
  refine ⟨heq s hs,?_⟩
  rw [g.kN4 hf U hreg t Γ
    (aEL.contMDiffAt (hJo.mem_nhds hs)) 1]
  have ae3 : aai f U t ∘ Γ =ᶠ[𝓝 s] Q ∘ γ :=
    eventually_nhds_iff.mpr ⟨J,heq,hJo,hs⟩
  rw [heq s hs,ae3.mfderiv_eq,mfderiv_comp s
    ((hQ.contMDiffAt (hV.mem_nhds hs.2)).mdifferentiableAt (by simp))
    ((hγ.contMDiffAt (hI.mem_nhds hs.1)).mdifferentiableAt (by simp))]
  rfl
end PoincareMT.aO
namespace PoincareMT.aO
private theorem kN5
    {n : ℕ} {M : Type*} [Qb M] [T3Space M]
    [Qd (Qa ℝ (Fin (n + 1))) M]
    [Qe (𝓡 (n + 1)) ∞ M]
    {g : PoincareMT.RiemannianMetric (n + 1) M}
    (D : PoincareMT.aO g) {f h : M → ℝ}
    (hf : Qo (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f)
    (hh : Qo (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ h)
    (U : TopologicalSpace.Opens M) {H r : ℝ}
    (hH : 0 ≤ H) (hr : 0 < r)
    (cqS : ∀ y ∈ U, (1 / 2 : ℝ) ≤ g.cV y (D.gradient f y) ∧
      g.cV y (D.gradient f y) ≤ 1)
    (d2P : ∀ y ∈ U, (1 / 2 : ℝ) ≤ g.cV y (D.gradient h y) ∧
      g.cV y (D.gradient h y) ≤ 1)
    (hpair : ∀ y ∈ U,
      g.inner y (D.gradient f y) (D.gradient h y) ≤ -(1 / 8 : ℝ))
    (eHu : ∀ y ∈ U, ∀ v : Qc (𝓡 (n + 1)) y,
      mvfderiv (𝓡 (n + 1)) f y v = 0 →
        D.k8 f y v v ≤ H * g.inner y v v)
    (eHv : ∀ y ∈ U, ∀ v : Qc (𝓡 (n + 1)) y,
      mvfderiv (𝓡 (n + 1)) h y v = 0 →
        D.k8 h y v v ≤ H * g.inner y v v)
    (hcomplete : PoincareMT.mC g) (p : M)
    (hball : {y | g.edist p y ≤ ENNReal.ofReal (40 * r)} ⊆ U) (t : ℝ) :
    ∃ (cO0 cyH : Set M) (cyI cyJ : M → M),
      IsOpen cO0 ∧ IsOpen cyH ∧
      {z | g.edist p z ≤ ENNReal.ofReal (3*r) ∧ f z ∈ Icc (t-2*r) t} ⊆ cO0 ∧
      {z | g.edist p z ≤ ENNReal.ofReal (3*r) ∧ f z ∈ Icc t (t+2*r)} ⊆ cyH ∧
      Qf (𝓡 (n+1)) (𝓡 (n+1)) ∞ cyI cO0 ∧
      Qf (𝓡 (n+1)) (𝓡 (n+1)) ∞ cyJ cyH ∧
      (∀ z ∈ cO0, cyI z ∈ U ∧ f (cyI z) = t ∧ (f z = t → cyI z = z)) ∧
      (∀ z ∈ cyH, cyJ z ∈ U ∧ f (cyJ z) = t ∧ (f z = t → cyJ z = z)) ∧
      (∀ z, g.edist p z ≤ ENNReal.ofReal (3*r) → f z ∈ Icc (t-2*r) t →
        ∀ v, g.cV (cyI z) (mfderiv (𝓡 (n+1)) (𝓡 (n+1)) cyI z v) ≤
          (9 * Real.exp (64*H*r)) * g.cV z v) ∧
      (∀ z, g.edist p z ≤ ENNReal.ofReal (3*r) → f z ∈ Icc t (t+2*r) →
        ∀ v, g.cV (cyJ z) (mfderiv (𝓡 (n+1)) (𝓡 (n+1)) cyJ z v) ≤
          (9 * Real.exp (64*H*r)) * g.cV z v) := by
  obtain ⟨cO0,cyI,cYE,dx0,sW3,bog,hneg,bl4⟩ :=
    D.sIa
      U.isOpen hf.contMDiffOn (by norm_num : (0:ℝ)<1/2) hH
      (fun z hz => (cqS z hz).1) eHu hcomplete p
      (by positivity : 0≤3*r) (by positivity : 0≤2*r)
      (by norm_num; linarith : 3*r+(2*r)/(1/2)≤40*r) hball t
  obtain ⟨cyH,δ,Φ,σ,bB7,hKpos,sW4,hδ,hΦ,hzero,amZ,hσ,a3W,bbG,hbpos⟩ :=
    D.sIm
      U.isOpen hf.contMDiffOn hh.contMDiffOn (by norm_num : (0:ℝ)<1/2) hH
      (by norm_num : (0:ℝ)<1/8) (fun z hz => (d2P z hz).1)
      (fun z hz => (d2P z hz).2) (fun z hz => (cqS z hz).2)
      eHv hpair hcomplete p (by positivity : 0≤3*r) (by positivity : 0≤16*r)
      (by norm_num; linarith : 3*r+(16*r)/(1/2)≤40*r) hball t
  let cyJ : M → M := fun z => Φ (σ z,z)
  have kN6 : {z | g.edist p z ≤ ENNReal.ofReal (3*r) ∧ f z ∈ Icc t (t+2*r)} ⊆ cyH := by
    rintro z ⟨hzd,hzf⟩
    exact hKpos ⟨hzd,hzf.1,by norm_num; linarith [hzf.2]⟩
  refine ⟨cO0,cyH,cyI,cyJ,cYE,bB7,dx0,kN6,bog,a3W,hneg,?_,?_,?_⟩
  · intro z hz
    exact ⟨(amZ z hz).1 _ (bbG z hz).1,(bbG z hz).2.1,(bbG z hz).2.2.2.2⟩
  · intro z hzd hzf v
    apply ((bl4 z hzd hzf).2 v).trans
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    calc
      _ ≤ Real.exp (64*H*r) := by
        apply Real.exp_le_exp.mpr
        norm_num
        nlinarith [mul_le_mul_of_nonneg_left (show t-f z≤2*r by linarith [hzf.1]) hH,
          mul_nonneg hH hr.le]
      _ ≤ 9 * Real.exp (64*H*r) := by nlinarith [Real.exp_pos (64*H*r)]
  · intro z hzd hzf v
    have hzK : g.edist p z ≤ ENNReal.ofReal (3*r) ∧ t ≤ f z ∧ f z ≤ t+(1/8)*(16*r) :=
      ⟨hzd,hzf.1,by norm_num; linarith [hzf.2]⟩
    apply ((hbpos z hzK).2 v).trans
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    norm_num
    nlinarith [mul_le_mul_of_nonneg_left (show f z-t≤2*r by linarith [hzf.2]) hH]
end PoincareMT.aO
theorem PoincareMT.aO.sxA
    {n : ℕ} {M : Type*} [TopologicalSpace M] [T3Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]
    [IsManifold (𝓡 (n + 1)) ∞ M]
    {g : PoincareMT.RiemannianMetric (n + 1) M}
    (D : PoincareMT.aO g) {f h : M → ℝ}
    (hf : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f)
    (hh : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ h)
    (U : TopologicalSpace.Opens M) {H r : ℝ}
    (hH : 0 ≤ H) (hr : 0 < r)
    (cqS : ∀ y ∈ U, (1 / 2 : ℝ) ≤ g.cV y (D.gradient f y) ∧
      g.cV y (D.gradient f y) ≤ 1)
    (d2P : ∀ y ∈ U, (1 / 2 : ℝ) ≤ g.cV y (D.gradient h y) ∧
      g.cV y (D.gradient h y) ≤ 1)
    (hpair : ∀ y ∈ U,
      g.inner y (D.gradient f y) (D.gradient h y) ≤ -(1 / 8 : ℝ))
    (eHu : ∀ y ∈ U, ∀ v : TangentSpace (𝓡 (n + 1)) y,
      mvfderiv (𝓡 (n + 1)) f y v = 0 →
        D.k8 f y v v ≤ H * g.inner y v v)
    (eHv : ∀ y ∈ U, ∀ v : TangentSpace (𝓡 (n + 1)) y,
      mvfderiv (𝓡 (n + 1)) h y v = 0 →
        D.k8 h y v v ≤ H * g.inner y v v)
    (hcomplete : PoincareMT.mC g) (p : M)
    (hball : {y | g.edist p y ≤ ENNReal.ofReal (40 * r)} ⊆ U) :
    ∃ hreg : ∀ y ∈ U, mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) f y ≠ 0,
      ∀ t : ℝ,
        letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
          ⟨finrank_euclideanSpace_fin⟩
        letI := Poincare.Geometry.Manifold.ahV.ahu hf U hreg n t
        letI := Poincare.Geometry.Manifold.ahV.alx hf U hreg n t
        let L := Poincare.Geometry.Manifold.ahV.akZ f U t
        let incl := Poincare.Geometry.Manifold.ahV.aai f U t
        let gL := g.arI hf U hreg t
        ∀ x y : L, incl x ∈ g.ball p r → incl y ∈ g.ball p r →
          gL.edist x y ≤ ENNReal.ofReal (9 * Real.exp (64 * H * r)) *
            g.edist (incl x) (incl y) ∧ Joined x y := by
  classical
  have hreg : ∀ y ∈ U, mfderiv (𝓡 (n+1)) 𝓘(ℝ,ℝ) f y ≠ 0 := by
    intro y hy
    apply (g.b8S f y).mp
    exact lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (cqS y hy).1
  refine ⟨hreg,fun t => ?_⟩
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n+1))) = n+1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let := ahu hf U hreg n t
  let := alx hf U hreg n t
  let L := akZ f U t
  let incl := aai f U t
  let gL := g.arI hf U hreg t
  dsimp only
  intro x y hx hy
  have hxt : f (incl x) = t := x.2
  have hyt : f (incl y) = t := y.2
  obtain ⟨ε,hε,γ,hγ,hγ0,hγ1,hlen,hfin,hbounds⟩ :=
    PoincareMT.aO.hc5 g hcomplete p hr (incl x) (incl y) hx hy
  have hI : Icc (0:ℝ) 1 ⊆ Ioo (-ε) (1+ε) := by
    intro s hs
    constructor <;> linarith [hs.1,hs.2]
  have aFm : ContMDiffOn 𝓘(ℝ,ℝ) (𝓡 (n+1)) ∞ γ (Ioo (-ε) (1+ε)) :=
    fun s hs => (PoincareMT.Conjugate.Realization.aVh hγ hs).contMDiffWithinAt
  have kN7 (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : γ s ∈ U :=
    hball ((hbounds s hs).1.trans (ENNReal.ofReal_le_ofReal (by linarith)))
  have hvalue : ∀ s ∈ Icc (0:ℝ) 1, |f (γ s)-t| ≤ 2*r := by
    intro s hs
    have he := PoincareMT.aO.kN2 g hf isOpen_Ioo
      aFm hI ENNReal.toReal_nonneg (fun z hz => (hbounds z hz).2.le)
      (fun z hz => (cqS _ (kN7 z hz)).2) s hs
    simpa only [hγ0,hxt] using he.trans hlen
  obtain ⟨cO0,cyH,cyI,cyJ,cYE,bB7,dx0,hKpos,bog,a3W,hneg,hpos,bl4,hbpos⟩ :=
    PoincareMT.aO.kN5 D hf hh U hH hr cqS d2P hpair
      eHu eHv hcomplete p hball t
  let eI6 := Ioo (-ε) (1+ε) ∩ γ ⁻¹' cO0
  let eI7 := Ioo (-ε) (1+ε) ∩ γ ⁻¹' cyH
  have gnX : IsOpen eI6 := aFm.continuousOn.isOpen_inter_preimage isOpen_Ioo cYE
  have dkz : IsOpen eI7 := aFm.continuousOn.isOpen_inter_preimage isOpen_Ioo bB7
  obtain ⟨dx1,kN8,eI8⟩ :=
    PoincareMT.aO.hc7 g hf U hreg t x isOpen_Ioo
      aFm cYE bog (fun z hz => ⟨(hneg z hz).1,(hneg z hz).2.1⟩)
  obtain ⟨eI9,kN9,hc8⟩ :=
    PoincareMT.aO.hc7 g hf U hreg t x isOpen_Ioo
      aFm bB7 a3W (fun z hz => ⟨(hpos z hz).1,(hpos z hz).2.1⟩)
  let q : ℝ → ℝ := fun s => f (γ s)-t
  let C : ℝ := 9*Real.exp (64*H*r)
  let d : ℝ := (g.edist (incl x) (incl y)).toReal
  have hq : ContinuousOn q (Icc (0:ℝ) 1) :=
    (hf.continuous.comp_continuousOn (aFm.continuousOn.mono hI)).sub continuousOn_const
  have hd9 (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (hqs : q s ≤ 0) :
      f (γ s) ∈ Icc (t-2*r) t := by
    have he := (abs_le.mp (hvalue s hs)).1
    dsimp only [q] at hqs
    exact ⟨by linarith,by linarith⟩
  have he4 (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (hqs : 0 ≤ q s) :
      f (γ s) ∈ Icc t (t+2*r) := by
    have he := (abs_le.mp (hvalue s hs)).2
    dsimp only [q] at hqs
    exact ⟨by linarith,by linarith⟩
  have crp (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (hqs : q s ≤ 0) : s ∈ eI6 :=
    ⟨hI hs,dx0 ⟨(hbounds s hs).1,hd9 s hs hqs⟩⟩
  have dNe (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (hqs : 0 ≤ q s) : s ∈ eI7 :=
    ⟨hI hs,hKpos ⟨(hbounds s hs).1,he4 s hs hqs⟩⟩
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hd : 0 ≤ d := ENNReal.toReal_nonneg
  have heq (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (hqs : q s = 0) : dx1 s = eI9 s := by
    apply (bHy f U t).injective
    rw [(eI8 s (crp s hs hqs.le)).1,(hc8 s (dNe s hs hqs.ge)).1]
    have hft : f (γ s) = t := sub_eq_zero.mp hqs
    rw [(hneg _ (crp s hs hqs.le).2).2.2 hft,
      (hpos _ (dNe s hs hqs.ge).2).2.2 hft]
  have gnY (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (hqs : q s ≤ 0) :
      gL.cV (dx1 s) (mfderiv 𝓘(ℝ,ℝ) (𝓡 n) dx1 s 1) ≤ C*d := by
    rw [(eI8 s (crp s hs hqs)).2]
    simpa only [(hbounds s hs).2] using
      bl4 (γ s) (hbounds s hs).1 (hd9 s hs hqs)
        (mfderiv 𝓘(ℝ,ℝ) (𝓡 (n+1)) γ s 1)
  have gnZ (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (hqs : 0 ≤ q s) :
      gL.cV (eI9 s) (mfderiv 𝓘(ℝ,ℝ) (𝓡 n) eI9 s 1) ≤ C*d := by
    rw [(hc8 s (dNe s hs hqs)).2]
    simpa only [(hbounds s hs).2] using
      hbpos (γ s) (hbounds s hs).1 (he4 s hs hqs)
        (mfderiv 𝓘(ℝ,ℝ) (𝓡 (n+1)) γ s 1)
  have hq0 : q 0 = 0 := by simp only [q,hγ0,hxt,sub_self]
  have hq1 : q 1 = 0 := by simp only [q,hγ1,hyt,sub_self]
  have hΓ0 : dx1 0 = x := by
    apply (bHy f U t).injective
    rw [(eI8 0 (crp 0 (by simp) hq0.le)).1,
      (hneg _ (crp 0 (by simp) hq0.le).2).2.2 (by simpa only [hγ0] using hxt)]
    exact hγ0
  have hΓ1 : dx1 1 = y := by
    apply (bHy f U t).injective
    rw [(eI8 1 (crp 1 (by simp) hq1.le)).1,
      (hneg _ (crp 1 (by simp) hq1.le).2).2.2 (by simpa only [hγ1] using hyt)]
    exact hγ1
  have hdist := gL.nX9 zero_le_one (mul_nonneg hC hd)
    q hq dx1 eI9 gnX dkz kN8 kN9 crp dNe heq gnY gnZ
  dsimp only at hdist
  simp only [hq0,hq1,le_refl,ite_true,hΓ0,hΓ1,sub_zero,mul_one] at hdist
  have hbound : gL.edist x y ≤ ENNReal.ofReal C * g.edist (incl x) (incl y) := by
    simpa only [ENNReal.ofReal_mul hC,d,ENNReal.ofReal_toReal hfin] using hdist
  refine ⟨hbound,?_⟩
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : L → Type _) :=
    ⟨gL.toRiemannianMetric⟩
  have hfinite : gL.edist x y < ⊤ :=
    hbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin.lt_top)
  obtain ⟨η,hη0,hη1,hη,_⟩ := Manifold.exists_lt_of_riemannianEDist_lt hfinite
  exact ⟨Path.ofLine hη.continuousOn hη0 hη1⟩
end
end
section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff ENNReal Convolution
open Poincare.Analysis.Sobolev
open Poincare.Analysis.Sobolev.Weak Poincare.Analysis.Sobolev.dMN
open Poincare.Analysis.Sobolev.Euclidean
open Poincare.Analysis.Sobolev.dM7
noncomputable section
namespace PoincareMT.q6
private abbrev Plane := Qa ℝ (Fin 2)
theorem nWn
    {n : ℕ} {p q : ℝ≥0∞} (hp : 1 ≤ p) (bHW : p ≠ ⊤) (hq : 1 ≤ q)
    [ENNReal.HolderConjugate q p]
    {O : Set Plane} (hO : IsOpen O)
    {F du : Fin n → Fin 2 → Plane → ℝ} {b u : Fin n → Plane → ℝ}
    {ξ H W : Plane → ℝ} {ν B δ C₀ : ℝ}
    (hν : 0 < ν)
    (cQ : B * δ ≤ ν / 4)
    (hH : ∀ x, 0 ≤ H x) (hW : ∀ x, 0 ≤ W x)
    (hF : ∀ k i, MemLp (F k i) q volume) (hb : ∀ k, Integrable (b k))
    (hu : ∀ k, Qt (u k)) (hdu : ∀ k i, MemLp (du k i) p volume)
    (aaj : ∀ k i, aaK i (du k i) (u k) univ)
    (hξ : Qg ℝ ∞ ξ) (hξc : Qm ξ) (hξO : tsupport ξ ⊆ O)
    (heq : ∀ k (φ : Plane → ℝ), Qg ℝ ∞ φ → Qm φ →
      tsupport φ ⊆ O →
      (∫ x, ∑ i : Fin 2, F k i x * fderiv ℝ φ x (EuclideanSpace.single i 1)) =
        ∫ x, b k x * φ x)
    (atg : ∀ x, ν * H x - C₀ ≤ ∑ k, ∑ i, F k i x * du k i x)
    (hsource : ∀ x, (∑ k, b k x * u k x) ≤ B * δ * H x)
    (mD : ∀ x, (∑ k, ∑ i, F k i x * u k x *
      fderiv ℝ ξ x (EuclideanSpace.single i 1)) ^ 2 ≤
      B ^ 2 * δ ^ 2 * H x * W x *
        ∑ i : Fin 2, (fderiv ℝ ξ x (EuclideanSpace.single i 1)) ^ 2)
    (hHI : Integrable (fun x => H x * ξ x ^ 2))
    (hWI : Integrable (fun x => W x *
      ∑ i : Fin 2, (fderiv ℝ ξ x (EuclideanSpace.single i 1)) ^ 2)) :
    ν / 2 * (∫ x, H x * ξ x ^ 2) ≤ C₀ * (∫ x, ξ x ^ 2) +
      (4 * B ^ 2 * δ ^ 2 / ν) *
        ∫ x, W x * ∑ i : Fin 2, (fderiv ℝ ξ x (EuclideanSpace.single i 1)) ^ 2 := by
  let : Fact (1 ≤ p) := ⟨hp⟩
  let : Fact (1 ≤ q) := ⟨hq⟩
  let dξ (i : Fin 2) (x : Plane) := fderiv ℝ ξ x (EuclideanSpace.single i 1)
  let v (k : Fin n) (x : Plane) := ξ x ^ 2 * u k x
  let dv (k : Fin n) (i : Fin 2) (x : Plane) :=
    ξ x ^ 2 * du k i x + 2 * ξ x * dξ i x * u k x
  have gnw : Qm (fun x => ξ x ^ 2) := by
    exact hξc.of_isClosed_subset (isClosed_tsupport _) <|
      tsupport_comp_subset (g := fun t : ℝ => t ^ 2) (by simp) ξ
  have sTC : MemLp (fun x => ξ x ^ 2) ⊤ volume :=
    (hξ.continuous.pow 2).memLp_of_hasCompactSupport gnw
  have hdξ (i : Fin 2) : Qt (dξ i) :=
    (hξ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdv (k : Fin n) (i : Fin 2) : MemLp (dv k i) p volume := by
    apply ((hdu k i).mul' sTC).add
    have hc : Qt (fun x => 2 * ξ x * dξ i x * u k x) :=
      ((continuous_const.mul hξ.continuous).mul (hdξ i)).mul (hu k)
    exact hc.memLp_of_hasCompactSupport ((hξc.mul_left.mul_right).mul_right)
  have hv (k : Fin n) : MemLp (v k) ⊤ volume :=
    ((hξ.continuous.pow 2).mul (hu k)).memLp_of_hasCompactSupport gnw.mul_right
  have hleft (k : Fin n) (i : Fin 2) : Integrable (fun x => F k i x * dv k i x) :=
    memLp_one_iff_integrable.mp ((hdv k i).mul' (hF k i))
  have hright (k : Fin n) : Integrable (fun x => b k x * v k x) :=
    memLp_one_iff_integrable.mp ((hv k).mul' (memLp_one_iff_integrable.mpr (hb k)))
  let L (x : Plane) := ∑ k, ∑ i, F k i x * dv k i x
  let T (x : Plane) := ∑ k, b k x * v k x
  have hLI : Integrable L := integrable_finsetSum _ fun k _ =>
    integrable_finsetSum _ fun i _ => hleft k i
  have hTI : Integrable T := integrable_finsetSum _ fun k _ => hright k
  have hLT : (∫ x, L x) = ∫ x, T x := by
    rw [show L = fun x => ∑ k, ∑ i, F k i x * dv k i x from rfl,
      integral_finsetSum _ (fun k _ => integrable_finsetSum _ fun i _ => hleft k i),
      show T = fun x => ∑ k, b k x * v k x from rfl,
      integral_finsetSum _ (fun k _ => hright k)]
    apply Finset.sum_congr rfl
    intro k _
    exact sTD hp bHW hq hO (hF k) (hb k)
      (hu k) (hdu k) (aaj k) hξ hξc hξO (heq k)
  have hξI : Integrable (fun x => ξ x ^ 2) :=
    (hξ.continuous.pow 2).integrable_of_hasCompactSupport gnw
  have hpoint (x : Plane) : ν / 2 * (H x * ξ x ^ 2) ≤
      L x - T x + C₀ * ξ x ^ 2 +
        (4 * B ^ 2 * δ ^ 2 / ν) * (W x * ∑ i, dξ i x ^ 2) := by
    let Z := ∑ k, ∑ i, F k i x * u k x * dξ i x
    have hG : 0 ≤ ∑ i : Fin 2, dξ i x ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hHx := hH x
    have hWx := hW x
    have aRM : 2 * (-(ξ x * Z)) ≤ ν / 4 * (H x * ξ x ^ 2) +
        (4 * B ^ 2 * δ ^ 2 / ν) * (W x * ∑ i, dξ i x ^ 2) := by
      apply two_mul_le_add_of_sq_le_mul (by positivity) (by positivity)
      calc
        (-(ξ x * Z)) ^ 2 = ξ x ^ 2 * Z ^ 2 := by ring
        _ ≤ ξ x ^ 2 * (B ^ 2 * δ ^ 2 * H x * W x * ∑ i, dξ i x ^ 2) :=
          mul_le_mul_of_nonneg_left (mD x) (sq_nonneg _)
        _ = _ := by field_simp
    have hc := mul_le_mul_of_nonneg_left (atg x) (sq_nonneg (ξ x))
    have hs := mul_le_mul_of_nonneg_left (hsource x) (sq_nonneg (ξ x))
    have hsm := mul_le_mul_of_nonneg_right cQ
      (mul_nonneg (hH x) (sq_nonneg (ξ x)))
    have hL : L x = ξ x ^ 2 * (∑ k, ∑ i, F k i x * du k i x) + 2 * ξ x * Z := by
      simp only [L, dv, Z, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro k _ <;>
        apply Finset.sum_congr rfl <;> intro i _ <;> ring
    have hT : T x = ξ x ^ 2 * (∑ k, b k x * u k x) := by
      simp only [T, v, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [hL, hT]
    nlinarith
  have hbound := integral_mono (hHI.const_mul (ν / 2))
    (((hLI.sub hTI).add (hξI.const_mul C₀)).add
      (hWI.const_mul (4 * B ^ 2 * δ ^ 2 / ν))) hpoint
  rw [integral_const_mul, integral_add' ((hLI.sub hTI).add (hξI.const_mul C₀))
      (hWI.const_mul (4 * B ^ 2 * δ ^ 2 / ν)),
    integral_add' (hLI.sub hTI) (hξI.const_mul C₀), integral_sub' hLI hTI,
    hLT, sub_self, zero_add, integral_const_mul, integral_const_mul] at hbound
  exact hbound
def bVX {E : Type*} [Qj E] [Qs ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (c alpha : ℝ) (v : E) : E →L[ℝ] ℝ :=
  (2 * alpha * (c + B v v) ^ (alpha - 1)) • B v
theorem sTE
    {E : Type*} [Qj E] [Qs ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : ∀ v, 0 ≤ B v v)
    (hsymm : ∀ v w, B v w = B w v) {c : ℝ} (hc : 0 < c) (alpha : ℝ) (v : E) :
    Qv (fun w => (c + B w w) ^ alpha) (bVX B c alpha v) v := by
  have hQ : Qv (fun w => c + B w w) ((2 : ℝ) • B v) v := by
    have hd := (hasFDerivAt_const c v).add (B.hasFDerivAt.clm_apply (hasFDerivAt_id v))
    have heq : (B v).comp (ContinuousLinearMap.id ℝ E) + B.flip v = (2 : ℝ) • B v := by
      ext w
      simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.flip_apply]
      rw [hsymm w v]
      ring
    simpa only [zero_add, id_eq, heq, Pi.add_def] using! hd
  have hr := hQ.rpow_const (p := alpha) (Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg hc (hB v))))
  convert hr using 1
  ext w
  simp only [bVX, smul_apply, smul_eq_mul]
  ring
theorem sS4
    {E : Type*} [Qj E] [Qs ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : ∀ v, 0 ≤ B v v)
    (hsymm : ∀ v w, B v w = B w v) {c alpha : ℝ} (hc : 0 ≤ c) (ha : 1 ≤ alpha)
    (v w : E) :
    alpha * ((c + B v v) ^ (alpha - 1) + (c + B w w) ^ (alpha - 1)) *
      B (v - w) (v - w) ≤ (bVX B c alpha v - bVX B c alpha w) (v - w) := by
  let a := (c + B v v) ^ (alpha - 1)
  let b := (c + B w w) ^ (alpha - 1)
  have hm : 0 ≤ (a - b) * (B v v - B w w) := by
    by_cases h : B v v ≤ B w w
    · have hab : a ≤ b := Real.rpow_le_rpow (add_nonneg hc (hB v))
        (add_le_add (le_refl c) h) (by linarith)
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hab) (sub_nonpos.mpr h)
    · have hab : b ≤ a := Real.rpow_le_rpow (add_nonneg hc (hB w))
        (add_le_add (le_refl c) (le_of_not_ge h)) (by linarith)
      exact mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr (le_of_not_ge h))
  have heq : (bVX B c alpha v - bVX B c alpha w) (v - w) -
      alpha * (a + b) * B (v - w) (v - w) =
        alpha * ((a - b) * (B v v - B w w)) := by
    simp only [bVX, sub_apply, smul_apply, smul_eq_mul, map_sub]
    rw [hsymm w v]
    dsimp only [a, b]
    ring
  have hp := mul_nonneg (show 0 ≤ alpha by linarith) hm
  rw [← heq] at hp
  exact sub_nonneg.mp hp
def fEE {E : Type*} [Qj E] [Qs ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (c alpha : ℝ) (v : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  (2 * alpha * (c + B v v) ^ (alpha - 1)) • B +
    ((4 * alpha * (alpha - 1) * (c + B v v) ^ (alpha - 2)) • B v).smulRight (B v)
theorem sTF
    {E : Type*} [Qj E] [Qs ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : ∀ v, 0 ≤ B v v)
    (hsymm : ∀ v w, B v w = B w v) {c : ℝ} (hc : 0 < c) (alpha : ℝ) (v : E) :
    Qv (bVX B c alpha) (fEE B c alpha v) v := by
  have hQ : Qv (fun w => c + B w w) ((2 : ℝ) • B v) v := by
    simpa only [Real.rpow_one, bVX, mul_one, sub_self, Real.rpow_zero]
      using sTE B hB hsymm hc 1 v
  have hpow := hQ.rpow_const (p := alpha - 1)
    (Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg hc (hB v))))
  have hd := (hpow.const_mul (2 * alpha)).smul B.hasFDerivAt
  have heq : (2 * alpha) • (((alpha - 1) * (c + B v v) ^ (alpha - 1 - 1)) •
      ((2 : ℝ) • B v)) =
      (4 * alpha * (alpha - 1) * (c + B v v) ^ (alpha - 2)) • B v := by
    rw [show alpha - 1 - 1 = alpha - 2 by ring]
    simp only [smul_smul]
    congr 1
    ring
  simpa only [bVX, fEE, Pi.smul_def, heq] using! hd
theorem sTG
    {E : Type*} [Qj E] [Qs ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : ∀ v, 0 ≤ B v v)
    {c alpha : ℝ} (hc : 0 ≤ c) (ha : 1 ≤ alpha) (v w : E) :
    2 * alpha * (c + B v v) ^ (alpha - 1) * B w w ≤
      fEE B c alpha v w w := by
  have hq : 0 ≤ (c + B v v) ^ (alpha - 2) := Real.rpow_nonneg (add_nonneg hc (hB v)) _
  have hp := mul_nonneg
    (mul_nonneg (mul_nonneg (by positivity : 0 ≤ 4 * alpha) (by linarith : 0 ≤ alpha - 1)) hq)
    (sq_nonneg (B v w))
  simpa only [fEE, add_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.smulRight_apply, pow_two, mul_assoc] using
    le_add_of_nonneg_right (a := 2 * alpha * (c + B v v) ^ (alpha - 1) * B w w) hp
theorem sTH
    {p r t : ℝ≥0∞} (hp : 1 ≤ p) (bHW : p ≠ ⊤)
    [Fact (1 ≤ r)] [Fact (1 ≤ t)]
    [ENNReal.HolderTriple p p t] [ENNReal.HolderConjugate r t]
    {O : Set Plane} (hO : IsOpen O) {H W u ξ : Plane → ℝ}
    {du : Fin 2 → Plane → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hH : Integrable H) (hW : MemLp W r volume) (hW0 : ∀ x, 0 ≤ W x)
    (hu : Qt u) (hdu : ∀ i, MemLp (du i) p volume)
    (aaj : ∀ i, aaK i (du i) u univ)
    (hξ : Qg ℝ ∞ ξ) (hξc : Qm ξ) (hξO : tsupport ξ ⊆ O)
    (hbound : ∀ φ : Plane → ℝ, Qg ℝ ∞ φ → Qm φ →
      tsupport φ ⊆ O →
      (∫ x, H x * φ x ^ 2) ≤ c *
        ∫ x, W x * ∑ i : Fin 2, (fderiv ℝ φ x (EuclideanSpace.single i 1)) ^ 2)
    (k : Fin 2) (h : ℝ) :
    (∫ x, H x * (ξ x * oI k h u x) ^ 2) ≤ 2 * c *
      ((∫ x, W x * ∑ i : Fin 2, (ξ x * oI k h (du i) x) ^ 2) +
        ∫ x, W x * ∑ i : Fin 2,
          (fderiv ℝ ξ x (EuclideanSpace.single i 1) * oI k h u x) ^ 2) := by
  let : Fact (1 ≤ p) := ⟨hp⟩
  let v (x : Plane) := ξ x * oI k h u x
  let a (i : Fin 2) (x : Plane) := ξ x * oI k h (du i) x
  let b (i : Fin 2) (x : Plane) :=
    fderiv ℝ ξ x (EuclideanSpace.single i 1) * oI k h u x
  have hcont := faI k h hu
  have ha (i : Fin 2) : MemLp (a i) p volume :=
    (cYw (hdu i) k h).mul'
      (hξ.continuous.memLp_of_hasCompactSupport hξc : MemLp ξ ⊤ volume)
  have hb (i : Fin 2) : MemLp (b i) p volume :=
    (((hξ.continuous_fderiv (by simp)).clm_apply continuous_const).mul hcont
      ).memLp_of_hasCompactSupport ((hξc.fderiv_apply (𝕜 := ℝ) _).mul_right)
  have hw (i : Fin 2) : aaK i (a i + b i) v univ := by
    have hd := gnx.jiG k i h
      (by simpa only [Measure.restrict_univ] using hu.locallyIntegrable)
      (by simpa only [Measure.restrict_univ] using (hdu i).locallyIntegrable hp) (aaj i)
    exact hd.bVZ isOpen_univ hξ
      (by simpa only [Measure.restrict_univ] using hcont.locallyIntegrable)
      (by simpa only [Measure.restrict_univ] using
        (cYw (hdu i) k h).locallyIntegrable hp)
  have ht := sTI (t := t) hp bHW hO hH hW
    (hξ.continuous.mul hcont) hξc.mul_right (tsupport_mul_subset_left.trans hξO)
    (fun i => (ha i).add (hb i)) hw hbound
  have hi {f : Plane → ℝ} (hf : MemLp f p volume) : Integrable (fun x => W x * f x ^ 2) := by
    have hsq : MemLp (fun x => f x ^ 2) t volume := by simpa only [pow_two] using hf.mul' hf
    exact memLp_one_iff_integrable.mp (hsq.mul' hW)
  have hs (f : Fin 2 → Plane → ℝ) (hf : ∀ i, MemLp (f i) p volume) :
      Integrable (fun x => W x * ∑ i : Fin 2, f i x ^ 2) := by
    simp_rw [Finset.mul_sum]
    exact integrable_finsetSum _ (fun i _ => hi (hf i))
  have aWf : (∫ x, W x * ∑ i : Fin 2, (a i x + b i x) ^ 2) ≤
      2 * ((∫ x, W x * ∑ i : Fin 2, a i x ^ 2) +
        ∫ x, W x * ∑ i : Fin 2, b i x ^ 2) := by
    calc
      _ ≤ ∫ x, 2 * ((W x * ∑ i : Fin 2, a i x ^ 2) +
          W x * ∑ i : Fin 2, b i x ^ 2) := by
        apply integral_mono (hs (fun i => a i + b i) (fun i => (ha i).add (hb i)))
          (((hs a ha).add (hs b hb)).const_mul 2)
        intro x
        have he : (∑ i : Fin 2, (a i x + b i x) ^ 2) ≤
            2 * ((∑ i : Fin 2, a i x ^ 2) + ∑ i : Fin 2, b i x ^ 2) := by
          calc
            _ ≤ ∑ i : Fin 2, 2 * (a i x ^ 2 + b i x ^ 2) :=
              Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (a i x - b i x)]
            _ = _ := by rw [← Finset.mul_sum, Finset.sum_add_distrib]
        exact (mul_le_mul_of_nonneg_left he (hW0 x)).trans_eq (by
          dsimp only [Pi.add_apply]
          ring)
      _ = _ := by rw [integral_const_mul, integral_add (hs a ha) (hs b hb)]
  exact ht.trans ((mul_le_mul_of_nonneg_left aWf hc).trans_eq (by ring))
theorem nWs
    {n : ℕ} {p q r t : ℝ≥0∞} (hp : 1 ≤ p) (bHW : p ≠ ⊤) (hq : 1 ≤ q)
    [Fact (1 ≤ r)] [Fact (1 ≤ t)]
    [ENNReal.HolderConjugate q p] [ENNReal.HolderTriple p p t]
    [ENNReal.HolderConjugate r t]
    {O : Set Plane} (hO : IsOpen O)
    {F du : Fin n → Fin 2 → Plane → ℝ} {b u : Fin n → Plane → ℝ}
    {ξ H W : Plane → ℝ} {ν B κ : ℝ}
    (hν : 0 < ν) (hB : 0 ≤ B) (hκ : 0 ≤ κ) (cQ : 2 * B * κ ≤ ν / 2)
    (hH : Integrable H) (hW : MemLp W r volume) (hW0 : ∀ x, 0 ≤ W x)
    (hF : ∀ a i, MemLp (F a i) q volume) (hb : ∀ a, Integrable (b a))
    (hu : ∀ a, Qt (u a)) (hdu : ∀ a i, MemLp (du a i) p volume)
    (aaj : ∀ a i, aaK i (du a i) (u a) univ)
    (hξ : Qg ℝ ∞ ξ) (hξc : Qm ξ) (hξO : tsupport ξ ⊆ O)
    (heq : ∀ a (φ : Plane → ℝ), Qg ℝ ∞ φ → Qm φ →
      tsupport φ ⊆ O →
      (∫ x, ∑ i : Fin 2, F a i x * fderiv ℝ φ x (EuclideanSpace.single i 1)) =
        ∫ x, b a x * φ x)
    (aoS : ∀ φ : Plane → ℝ, Qg ℝ ∞ φ → Qm φ →
      tsupport φ ⊆ O → (∫ x, H x * φ x ^ 2) ≤ κ *
        ∫ x, W x * ∑ i : Fin 2, (fderiv ℝ φ x (EuclideanSpace.single i 1)) ^ 2)
    (k : Fin 2) {h : ℝ} (hh : h ≠ 0) (hsupp : cthickening |h| (tsupport ξ) ⊆ O)
    (hpoint : ∀ x,
      ν * (W x * ∑ a : Fin n, ∑ i : Fin 2, (ξ x * oI k h (du a i) x) ^ 2) ≤
        (∑ a : Fin n, ∑ i : Fin 2, oI k h (F a i) x *
          (ξ x ^ 2 * oI k h (du a i) x + 2 * ξ x *
            fderiv ℝ ξ x (EuclideanSpace.single i 1) * oI k h (u a) x)) -
        (∑ a : Fin n, oI k h (b a) x * (ξ x ^ 2 * oI k h (u a) x)) +
        B * ((H x * ξ x ^ 2 + ∑ a : Fin n, H x * (ξ x * oI k h (u a) x) ^ 2) +
          W x * ∑ a : Fin n, ∑ i : Fin 2,
            (fderiv ℝ ξ x (EuclideanSpace.single i 1) * oI k h (u a) x) ^ 2)) :
    (∫ x, W x * ∑ a : Fin n, ∑ i : Fin 2, (ξ x * oI k h (du a i) x) ^ 2) ≤
      (2 * B / ν) * ((∫ x, H x * ξ x ^ 2) + (1 + 2 * κ) *
        ∫ x, W x * ∑ a : Fin n, ∑ i : Fin 2,
          (fderiv ℝ ξ x (EuclideanSpace.single i 1) * oI k h (u a) x) ^ 2) := by
  let dξ (i : Fin 2) (x : Plane) := fderiv ℝ ξ x (EuclideanSpace.single i 1)
  let U (a : Fin n) := oI k h (u a)
  let A (a : Fin n) (i : Fin 2) (x : Plane) := ξ x * oI k h (du a i) x
  let J (a : Fin n) (i : Fin 2) (x : Plane) := dξ i x * U a x
  let V (a : Fin n) (x : Plane) := ξ x ^ 2 * U a x
  let DV (a : Fin n) (i : Fin 2) (x : Plane) :=
    ξ x ^ 2 * oI k h (du a i) x + 2 * ξ x * dξ i x * U a x
  have hUc (a : Fin n) : Qt (U a) := faI k h (hu a)
  have hAc (a : Fin n) (i : Fin 2) : MemLp (A a i) p volume :=
    (cYw (hdu a i) k h).mul'
      (hξ.continuous.memLp_of_hasCompactSupport hξc : MemLp ξ ⊤ volume)
  have hJc (a : Fin n) (i : Fin 2) : MemLp (J a i) p volume :=
    (((hξ.continuous_fderiv (by simp)).clm_apply continuous_const).mul (hUc a)
      ).memLp_of_hasCompactSupport ((hξc.fderiv_apply (𝕜 := ℝ) _).mul_right)
  have sTJ : Qm (fun x => ξ x ^ 2) :=
    hξc.of_isClosed_subset (isClosed_tsupport _)
      (tsupport_comp_subset (g := fun s : ℝ => s ^ 2) (by simp) ξ)
  have hV (a : Fin n) : MemLp (V a) ⊤ volume :=
    ((hξ.continuous.pow 2).mul (hUc a)).memLp_of_hasCompactSupport sTJ.mul_right
  have hDV (a : Fin n) (i : Fin 2) : MemLp (DV a i) p volume := by
    have fO : MemLp (fun x => ξ x * A a i x) p volume := (hAc a i).mul'
      (hξ.continuous.memLp_of_hasCompactSupport hξc : MemLp ξ ⊤ volume)
    have kJ : MemLp (fun x => (2 * ξ x) * J a i x) p volume := (hJc a i).mul'
      ((continuous_const.mul hξ.continuous).memLp_of_hasCompactSupport hξc.mul_left :
        MemLp (fun x => 2 * ξ x) ⊤ volume)
    convert fO.add kJ using 1
    funext x
    dsimp only [A, J, DV, Pi.add_apply]
    ring
  have aek {v : Plane → ℝ} (hv : MemLp v p volume) :
      Integrable (fun x => W x * v x ^ 2) := by
    have hsq : MemLp (fun x => v x ^ 2) t volume := by simpa only [pow_two] using hv.mul' hv
    exact memLp_one_iff_integrable.mp (hsq.mul' hW)
  have aqO (f : Fin n → Fin 2 → Plane → ℝ) (hf : ∀ a i, MemLp (f a i) p volume) :
      Integrable (fun x => W x * ∑ a : Fin n, ∑ i : Fin 2, f a i x ^ 2) := by
    simp_rw [Finset.mul_sum]
    exact integrable_finsetSum _ fun a _ =>
      integrable_finsetSum _ fun i _ => aek (hf a i)
  have hAI := aqO A hAc
  have hJI := aqO J hJc
  have hPI (a : Fin n) : Integrable (fun x => H x * (ξ x * U a x) ^ 2) := by
    have hc := (hξ.continuous.mul (hUc a)).pow 2
    have hs : Qm (fun x => (ξ x * U a x) ^ 2) :=
      hξc.mul_right.of_isClosed_subset (isClosed_tsupport _)
        (tsupport_comp_subset (g := fun s : ℝ => s ^ 2) (by simp) (fun x => ξ x * U a x))
    exact memLp_one_iff_integrable.mp
      ((hc.memLp_of_hasCompactSupport hs : MemLp _ ⊤ volume).mul'
        (memLp_one_iff_integrable.mpr hH))
  have hKI : Integrable (fun x => H x * ξ x ^ 2) := by
    have hs : Qm (fun x => ξ x ^ 2) := hξc.of_isClosed_subset
      (isClosed_tsupport _) (tsupport_comp_subset (g := fun s : ℝ => s ^ 2) (by simp) ξ)
    exact memLp_one_iff_integrable.mp
      (((hξ.continuous.pow 2).memLp_of_hasCompactSupport hs : MemLp _ ⊤ volume).mul'
        (memLp_one_iff_integrable.mpr hH))
  let L (x : Plane) := ∑ a : Fin n, ∑ i : Fin 2, oI k h (F a i) x * DV a i x
  let T (x : Plane) := ∑ a : Fin n, oI k h (b a) x * V a x
  have hLI : Integrable L := integrable_finsetSum _ fun a _ =>
    integrable_finsetSum _ fun i _ => memLp_one_iff_integrable.mp
      ((hDV a i).mul' (cYw (hF a i) k h))
  have hTI : Integrable T := integrable_finsetSum _ fun a _ =>
    memLp_one_iff_integrable.mp ((hV a).mul'
      (cYw (memLp_one_iff_integrable.mpr (hb a)) k h))
  have ayt : (∫ x, L x) = ∫ x, T x := by
    rw [show L = fun x => ∑ a : Fin n, ∑ i : Fin 2,
        oI k h (F a i) x * DV a i x from rfl,
      integral_finsetSum _ (fun a _ => integrable_finsetSum _ fun i _ =>
        memLp_one_iff_integrable.mp ((hDV a i).mul'
          (cYw (hF a i) k h))),
      show T = fun x => ∑ a : Fin n, oI k h (b a) x * V a x from rfl,
      integral_finsetSum _ (fun a _ => memLp_one_iff_integrable.mp ((hV a).mul'
        (cYw (memLp_one_iff_integrable.mpr (hb a)) k h)))]
    apply Finset.sum_congr rfl
    intro a _
    exact sTK hp bHW hq hO (hF a) (hb a)
      (hu a) (hdu a) (aaj a) hξ hξc (heq a) k hh hsupp
  have aQh := Finset.sum_le_sum (fun a (_ : a ∈ (Finset.univ : Finset (Fin n))) =>
    sTH (t := t) hp bHW hO hκ hH hW hW0
      (hu a) (hdu a) (aaj a) hξ hξc hξO aoS k h)
  have jiH (f : Fin n → Fin 2 → Plane → ℝ) (hf : ∀ a i, MemLp (f a i) p volume) :
      (∫ x, W x * ∑ a : Fin n, ∑ i : Fin 2, f a i x ^ 2) =
        ∑ a : Fin n, ∫ x, W x * ∑ i : Fin 2, f a i x ^ 2 := by
    simp_rw [Finset.mul_sum]
    exact integral_finsetSum _ fun a _ => integrable_finsetSum _ fun i _ => aek (hf a i)
  have fEF : (∫ x, ∑ a : Fin n, H x * (ξ x * U a x) ^ 2) ≤
      2 * κ * ((∫ x, W x * ∑ a : Fin n, ∑ i : Fin 2, A a i x ^ 2) +
        ∫ x, W x * ∑ a : Fin n, ∑ i : Fin 2, J a i x ^ 2) := by
    rw [integral_finsetSum _ (fun a _ => hPI a), jiH A hAc, jiH J hJc]
    simpa only [U, A, J, dξ, mul_add, Finset.mul_sum, Finset.sum_add_distrib] using aQh
  have hmain := integral_mono (hAI.const_mul ν)
    ((hLI.sub hTI).add ((hKI.add (integrable_finsetSum _ (fun a _ => hPI a))
      |>.add hJI).const_mul B)) hpoint
  rw [integral_const_mul, integral_add' (hLI.sub hTI)
      (((hKI.add (integrable_finsetSum _ (fun a _ => hPI a))).add hJI).const_mul B),
    integral_sub' hLI hTI,
    ayt, sub_self, zero_add, integral_const_mul,
    integral_add' (hKI.add (integrable_finsetSum _ (fun a _ => hPI a))) hJI,
    integral_add' hKI (integrable_finsetSum _ (fun a _ => hPI a))] at hmain
  have hI0 : 0 ≤ ∫ x, W x * ∑ a : Fin n, ∑ i : Fin 2, A a i x ^ 2 :=
    integral_nonneg fun x => mul_nonneg (hW0 x)
      (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hsm := mul_le_mul_of_nonneg_right cQ hI0
  have hpB := mul_le_mul_of_nonneg_left fEF hB
  change (∫ x, W x * ∑ a : Fin n, ∑ i : Fin 2, A a i x ^ 2) ≤
    (2 * B / ν) * ((∫ x, H x * ξ x ^ 2) + (1 + 2 * κ) *
      ∫ x, W x * ∑ a : Fin n, ∑ i : Fin 2, J a i x ^ 2)
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hν).mpr
  nlinarith
theorem sTL
    {p r t : ℝ≥0∞} (hp : 1 ≤ p) (bHW : p ≠ ⊤) [Fact (1 ≤ r)]
    [ENNReal.HolderTriple p p t] [ENNReal.HolderConjugate r t]
    {u ξ W : Plane → ℝ} {du : Fin 2 → Plane → ℝ}
    (hu : Qt u) (huc : Qm u)
    (hdu : ∀ i, MemLp (du i) p volume)
    (aaj : ∀ i, aaK i (du i) u univ)
    (hξ : Qg ℝ ∞ ξ) (hξc : Qm ξ) (hW : MemLp W r volume) :
    ∃ C : Fin 2 → ℝ, (∀ i, 0 ≤ C i) ∧ ∀ (i k : Fin 2) (h : ℝ),
      Integrable (fun x => (W x + translate k h W x) *
        (fderiv ℝ ξ x (EuclideanSpace.single i 1) * oI k h u x) ^ 2) ∧
      (∫ x, (W x + translate k h W x) *
        (fderiv ℝ ξ x (EuclideanSpace.single i 1) * oI k h u x) ^ 2) ≤ C i := by
  obtain ⟨CU, hCU, djC⟩ := sTM hp bHW hu huc hdu aaj
  let d (i : Fin 2) (x : Plane) := fderiv ℝ ξ x (EuclideanSpace.single i 1)
  have hd (i : Fin 2) : MemLp (d i) ⊤ volume :=
    ((hξ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hξc.fderiv_apply (𝕜 := ℝ) _)
  let CV (i : Fin 2) := eLpNorm (d i) ⊤ volume * CU
  let CB (i : Fin 2) := (eLpNorm W r volume + eLpNorm W r volume) * (CV i * CV i)
  have hCV (i : Fin 2) : CV i < ⊤ := ENNReal.mul_lt_top (hd i).2 hCU
  have hCB (i : Fin 2) : CB i < ⊤ := ENNReal.mul_lt_top
    (ENNReal.add_lt_top.mpr ⟨hW.2, hW.2⟩) (ENNReal.mul_lt_top (hCV i) (hCV i))
  refine ⟨fun i => (CB i).toReal, fun i => ENNReal.toReal_nonneg, fun i k h => ?_⟩
  let U := oI k h u
  let V (x : Plane) := d i x * U x
  let S (x : Plane) := W x + translate k h W x
  have hU : MemLp U p volume := cYw
    (hu.memLp_of_hasCompactSupport huc) k h
  have hV : MemLp V p volume := hU.mul' (hd i)
  have emJ : eLpNorm V p volume ≤ CV i := by
    have hb := eLpNorm_smul_le_mul_eLpNorm (p := ⊤) (q := p) (r := p) hU.1 (hd i).1
    have hb' : eLpNorm V p volume ≤ eLpNorm (d i) ⊤ volume * eLpNorm U p volume := by
      simpa only [Pi.smul_def, smul_eq_mul, Pi.mul_def, V] using hb
    exact hb'.trans (mul_le_mul' le_rfl (djC k h))
  have hS : MemLp S r volume := hW.add (d3X k h hW)
  have cYx : eLpNorm S r volume ≤ eLpNorm W r volume + eLpNorm W r volume := by
    have ht : eLpNorm (translate k h W) r volume = eLpNorm W r volume :=
      eLpNorm_comp_measurePreserving hW.1
        (measurePreserving_add_right volume (h • EuclideanSpace.single k (1 : ℝ)))
    exact (eLpNorm_add_le hW.1 (d3X k h hW).1 Fact.out).trans_eq (by rw [ht])
  have dM9 : MemLp (fun x => V x ^ 2) t volume := by simpa only [pow_two] using hV.mul' hV
  have sTN : eLpNorm (fun x => V x ^ 2) t volume ≤ CV i * CV i := by
    have hb := eLpNorm_smul_le_mul_eLpNorm (p := p) (q := p) (r := t) hV.1 hV.1
    have hb' : eLpNorm (fun x => V x ^ 2) t volume ≤ eLpNorm V p volume *
        eLpNorm V p volume := by
      simpa only [Pi.smul_def, smul_eq_mul, Pi.mul_def, pow_two] using hb
    exact hb'.trans (mul_le_mul' emJ emJ)
  have hI : Integrable (fun x => S x * V x ^ 2) :=
    memLp_one_iff_integrable.mp (dM9.mul' hS)
  refine ⟨hI, ?_⟩
  have hprod : eLpNorm (fun x => S x * V x ^ 2) 1 volume ≤ CB i := by
    have hb := eLpNorm_smul_le_mul_eLpNorm (p := r) (q := t) (r := 1) dM9.1 hS.1
    have hb' : eLpNorm (fun x => S x * V x ^ 2) 1 volume ≤
        eLpNorm S r volume * eLpNorm (fun x => V x ^ 2) t volume := by
      simpa only [Pi.smul_def, smul_eq_mul, Pi.mul_def] using hb
    exact hb'.trans (mul_le_mul' cYx sTN)
  have hint : ‖∫ x, S x * V x ^ 2‖ₑ ≤ CB i := by
    apply (enorm_integral_le_lintegral_enorm _).trans
    simpa only [eLpNorm_one_eq_lintegral_enorm] using hprod
  have ht := ENNReal.toReal_mono (hCB i).ne hint
  have habs : |∫ x, S x * V x ^ 2| ≤ (CB i).toReal := by
    simpa only [Real.enorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] using ht
  exact (le_abs_self _).trans habs
theorem jiE {m : ℕ} {p r R : ℝ} (hp : 1 < p) (hrR : r < R)
    {center : aW} {u : aW → EuclideanSpace ℝ (Fin m)}
    {V : Fin 2 → aW → EuclideanSpace ℝ (Fin m)}
    (hu : ContinuousOn u (Metric.closedBall center R))
    (hup : MemLp u (ENNReal.ofReal p) (volume.restrict (Metric.ball center R)))
    (hV : ∀ i, MemLp (V i) (ENNReal.ofReal p) (volume.restrict (Metric.ball center R)))
    (hw : ∀ (i : Fin 2) (a : Fin m), aaK i (fun x => V i x a)
      (fun x => u x a) (Metric.ball center R)) :
    ∃ oF : aW → ℝ, ContDiff ℝ ∞ oF ∧ HasCompactSupport oF ∧
      tsupport oF ⊆ Metric.ball center R ∧
      (∀ x ∈ Metric.ball center r, oF x = 1 ∧ fderiv ℝ oF x = 0) ∧
      ∀ a : Fin m,
        let U := fun x => oF x * (u x a - u center a)
        let DU := fun i x => oF x * V i x a +
          fderiv ℝ oF x (EuclideanSpace.single i 1) * (u x a - u center a)
        Continuous U ∧ HasCompactSupport U ∧ MemLp U (ENNReal.ofReal p) volume ∧
          ∀ i : Fin 2, MemLp (DU i) (ENNReal.ofReal p) volume ∧
            aaK i (DU i) U univ := by
  let mu := volume.restrict (Metric.ball center R)
  let : IsFiniteMeasure mu := ⟨by
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top⟩
  obtain ⟨oF, alb, cyv, _, fD8, jiI⟩ :=
    aOi.apg.bzR
      (isCompact_closedBall center ((r + R) / 2)) isOpen_ball
      (Metric.closedBall_subset_ball (by linarith : (r + R) / 2 < R))
  refine ⟨oF, alb, cyv, jiI, ?_, ?_⟩
  · intro x hx
    have kNg : x ∈ Metric.ball center ((r + R) / 2) :=
      Metric.ball_subset_ball (by linarith : r ≤ (r + R) / 2) hx
    have he : oF =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds kNg)
        (fun y hy => fD8 y (Metric.ball_subset_closedBall hy))
    exact ⟨he.self_of_nhds, by simpa using he.fderiv_eq (𝕜 := ℝ)⟩
  · intro a
    have hp1 : 1 ≤ ENNReal.ofReal p := by
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp.le
    exact sTO isOpen_ball hp
      (((EuclideanSpace.proj a).continuous.comp_continuousOn
        (hu.mono Metric.ball_subset_closedBall)).sub continuousOn_const)
      ((hup.eval_piLp a).sub (memLp_const _)) (fun i => (hV i).eval_piLp a)
      (fun i => sTP isOpen_ball
        ((hup.eval_piLp a).locallyIntegrable hp1) (hw i a) (u center a))
      alb cyv jiI
end PoincareMT.q6
end
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
omit [T3Space M] in
private theorem sHN
    (D : aO g) {γ : ℝ → M}
    (hγ : g.og γ (Icc (0 : ℝ) 1))
    {U : Set M} (hU : IsOpen U) {f : M → ℝ}
    (hf : Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ f U)
    (hγU : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U)
    {R H : ℝ}
    (oM : ∀ t ∈ Icc (0 : ℝ) 1,
      g.cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) = R)
    (agQ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v : Qc (𝓡 n) (γ t),
      D.k8 f (γ t) v v ≤ H * g.inner (γ t) v v) :
    f (γ 1) ≤ f (γ 0) + deriv (f ∘ γ) 0 + H * R ^ 2 / 2 := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let F := f ∘ γ
  let V := fun t => mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1
  let A := fun t => D.k8 f (γ t) (V t) (V t)
  have fO (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      Ql F (deriv F t) t := by
    apply DifferentiableAt.hasDerivAt
    apply (contMDiffAt_iff_contDiffAt.mp
      (((hf.contMDiffAt (hU.mem_nhds (hγU t ht))).of_le
        (show (1 : ℕ∞ω) ≤ ∞ by simp)).comp t (hγ.contMDiffAt ht))).differentiableAt
      (by simp)
  have kJ (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      Ql (deriv F) (A t) t :=
    D.dMC hU hf hγ
      ⟨ht.1.le, ht.2.le⟩ (hγU t ⟨ht.1.le, ht.2.le⟩)
  have hA (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : A t ≤ H * R ^ 2 := by
    have hnorm := oM t ⟨ht.1.le, ht.2.le⟩
    have hinner : g.inner (γ t) (V t) (V t) = R ^ 2 := by
      change inner ℝ (V t) (V t) = R ^ 2
      rw [real_inner_self_eq_norm_sq]
      exact congrArg (fun a : ℝ => a ^ 2) hnorm
    simpa only [hinner] using agQ t ⟨ht.1.le, ht.2.le⟩ (V t)
  simpa only [F, Function.comp_apply, one_mul, one_pow, mul_one] using
    Poincare.Analysis.fDs
      (by norm_num : (0 : ℝ) ≤ 1) fO kJ hA
theorem sHO
    (D : aO g) (hc : mC g) (x : M)
    {R ε H : ℝ} (hR : 0 < R) (hε : 0 ≤ ε) (hH : 0 ≤ H)
    {U : Set M} (hU : IsOpen U)
    (hball : ∀ y, g.edist x y ≤ ENNReal.ofReal R → y ∈ U)
    {f : M → ℝ} (hf : Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ f U)
    (jG : ∀ y, g.edist x y ≤ ENNReal.ofReal R → f x - ε ≤ f y)
    (agQ : ∀ y, g.edist x y ≤ ENNReal.ofReal R →
      ∀ v : Qc (𝓡 n) y, D.k8 f y v v ≤ H * g.inner y v v) :
    g.cV x (D.gradient f x) ≤ ε / R + H * R / 2 := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let A := g.cV x (D.gradient f x)
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  rcases eq_or_lt_of_le hA with hzero | hpos
  · change A ≤ _
    rw [← hzero]
    positivity
  let v : Qc (𝓡 n) x := (-R / A) • D.gradient f x
  have hv : g.cV x v = R := by
    change ‖(-R / A) • D.gradient f x‖ = R
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hR.le) hA)]
    change -(-R / A) * A = R
    field_simp
  let γ := g.a5c hc x v
  obtain ⟨ow, hx, abx⟩ := g.b4y hc x v
  change γ 0 = x at hx
  have hγ : g.og γ (Icc (0 : ℝ) 1) := fun t _ => ow t (mem_univ _)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have oM (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      g.cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) = R := by
    exact (Poincare.aCt.enu g hγ ht h0).trans
      ((Poincare.aCt.eH6 g hγ h0 hx abx).symm.trans hv)
  have hdist (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      g.edist x (γ t) ≤ ENNReal.ofReal R := by
    have hh := Poincare.aCt.fDK g hγ oM h0 ht
    rw [hx, zero_sub, abs_neg, abs_of_nonneg ht.1] at hh
    exact hh.trans (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left hR.le ht.2))
  have hγU := fun t ht => hball (γ t) (hdist t ht)
  have cYf := sHN D hγ hU hf hγU oM
    (fun t ht => agQ (γ t) (hdist t ht))
  have hd : deriv (f ∘ γ) 0 = -R * A := by
    have hchain := congrArg (fun L => L (1 : ℝ))
      (mfderiv_comp 0
        ((hf.contMDiffAt (hU.mem_nhds (hγU 0 h0))).mdifferentiableAt (by simp))
        ((hγ.contMDiffAt h0).mdifferentiableAt (by simp)))
    rw [mfderiv_eq_fderiv] at hchain
    change deriv (f ∘ γ) 0 = mvfderiv (𝓡 n) f (γ 0)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 0 1) at hchain
    rw [g.jgQ hc x v, hx, ← D.aha] at hchain
    rw [hchain]
    dsimp only [v]
    rw [map_smul, smul_eq_mul]
    have hinner : g.inner x (D.gradient f x) (D.gradient f x) = A ^ 2 := by
      change inner ℝ (D.gradient f x) (D.gradient f x) = A ^ 2
      exact real_inner_self_eq_norm_sq _
    rw [hinner]
    field_simp
  rw [hx, hd] at cYf
  have nW := jG (γ 1) (hdist 1 h1)
  change A ≤ _
  apply (mul_le_mul_iff_right₀ hR).mp
  have cra : R * (ε / R + H * R / 2) = ε + H * R ^ 2 / 2 := by
    field_simp
  rw [cra]
  nlinarith
end PoincareMT.aO
end
section
open Set TopologicalSpace
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {D : aO g} {f : M → ℝ}
theorem sWt
    (hf : Qo (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hz : aIC D f)
    (x : M) (u v : Qc (𝓡 n) x) :
    D.curvature x u v (D.gradient f x) = 0 := by
  let e := trivializationAt (Qa ℝ (Fin n)) (Qc (𝓡 n)) x
  let X := FiberBundle.extend (Qa ℝ (Fin n)) u
  let Y := FiberBundle.extend (Qa ℝ (Fin n)) v
  have he := D.bOc e.open_baseSet X Y (D.gradient f)
    (aO.avC x u)
    (aO.avC x v)
    (D.bp1 hf).contMDiffOn (FiberBundle.mem_baseSet_trivializationAt _ _ x)
  have hzero (Z : (y : M) → Qc (𝓡 n) y) :
      (fun y => D.connection (D.gradient f) y (Z y)) = 0 := by
    funext y
    exact fEU hf hz y (Z y)
  have aaL : D.abO X Y (D.gradient f) x = 0 := by
    rw [aO.abO, hzero, hzero,
      fEU hf hz]
    simp
  simpa only [X, Y, FiberBundle.extend_apply_self] using he.symm.trans aaL
theorem kNS
    (hf : Qo (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hz : aIC D f)
    (x : M) (u v w : Qc (𝓡 n) x) :
    D.jW x u v w (D.gradient f x) = 0 := by
  rw [aO.jW, sWt hf hz]
  simp
private theorem cqY (x : M) (u v w z : Qc (𝓡 n) x) :
    D.jW x u v z w + D.jW x v w z u +
      D.jW x w u z v = 0 := by
  let e := trivializationAt (Qa ℝ (Fin n)) (Qc (𝓡 n)) x
  let X := FiberBundle.extend (Qa ℝ (Fin n)) u
  let Y := FiberBundle.extend (Qa ℝ (Fin n)) v
  let Z := FiberBundle.extend (Qa ℝ (Fin n)) w
  have hX := aO.avC x u
  have hY := aO.avC x v
  have hZ := aO.avC x w
  have hx := FiberBundle.mem_baseSet_trivializationAt (Qa ℝ (Fin n))
    (Qc (𝓡 n)) x
  have hb := D.d28 e.open_baseSet X Y Z hX hY hZ hx
  rw [D.bOc e.open_baseSet X Y Z hX hY hZ hx,
    D.bOc e.open_baseSet Y Z X hY hZ hX hx,
    D.bOc e.open_baseSet Z X Y hZ hX hY hx] at hb
  have hp := congrArg (fun a => g.inner x a z) hb
  simpa only [X, Y, Z, FiberBundle.extend_apply_self, map_add, add_apply,
    map_zero, zero_apply, aO.jW] using hp
theorem g99
    (hf : Qo (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hz : aIC D f)
    (x : M) (u v w : Qc (𝓡 n) x) :
    D.jW x (D.gradient f x) u v w = 0 := by
  let N := D.gradient f x
  have h₁ := cqY (D := D) x N u w v
  have h₂ := cqY (D := D) x N v u w
  have h₃ := cqY (D := D) x N w v u
  simp only [N, kNS hf hz, add_zero] at h₁ h₂ h₃
  have s₁ := D.awa x w N v u
  have s₂ := D.awa x u N w v
  have s₃ := D.awa x v N u w
  have t₁ := D.ayW x N w v u
  have t₂ := D.ayW x N u w v
  have t₃ := D.ayW x N v u w
  dsimp only [N] at s₁ s₂ s₃ t₁ t₂ t₃
  linarith
theorem nXQ
    (hf : Qo (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hz : aIC D f)
    (x : M) (u v w : Qc (𝓡 n) x) :
    D.jW x (D.gradient f x) u v w = 0 ∧
    D.jW x u (D.gradient f x) v w = 0 ∧
    D.jW x u v (D.gradient f x) w = 0 ∧
    D.jW x u v w (D.gradient f x) = 0 := by
  refine ⟨g99 hf hz x u v w, ?_, ?_,
    kNS hf hz x u v w⟩
  · rw [D.awa, g99 hf hz, neg_zero]
  · rw [D.ayW, kNS hf hz, neg_zero]
end PoincareMT.RiemannianMetric
end
section
open Set TopologicalSpace
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Bundle
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qd (Qa ℝ (Fin (n + 1))) M]
  [Qe (𝓡 (n + 1)) ∞ M]
theorem sWo
    (g : RiemannianMetric (n + 1) M) {f : M → ℝ}
    (hf : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f)
    (hreg : ∀ x, mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) f x ≠ 0) (hc : mC g) :
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    letI := ahu hf (⊤ : Opens M) (fun x _ => hreg x) n 0
    letI := alx hf (⊤ : Opens M) (fun x _ => hreg x) n 0
    mC (arI hf (⊤ : Opens M) (fun x _ => hreg x) 0 g) := by
  letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  letI := ahu hf (⊤ : Opens M) (fun x _ => hreg x) n 0
  letI := alx hf (⊤ : Opens M) (fun x _ => hreg x) n 0
  apply je9
    (arI hf (⊤ : Opens M) (fun x _ => hreg x) 0 g) g
    (aTb hf (⊤ : Opens M) (fun x _ => hreg x) n 0)
    (F := aFs f)
  · refine ⟨bHy f (⊤ : Opens M) 0, ?_⟩
    rw [sWh]
    exact isClosed_singleton.preimage hf.continuous
  · exact d2y hf (⊤ : Opens M) (fun x _ => hreg x) 0 g
  · exact hc
end PoincareMT.RiemannianMetric
end
