-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Analysis.Meromorphic.NormalForm
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import RMSatoTate.Defs.Analytic
public import RMSatoTate.Defs.Core
public import RMSatoTate.Defs.Scope
public import RMSatoTate.Proofs.Section3Comparison

/-!
# Section 4 Proofs (Remark 4.2, Lemma 4.3, and Theorem 4.1)

Complete proofs of:
- `remark_4_2_explicit_poles` (separated `GalP' ↠ GalP` inflation with unconditional
  `Even m → twistHomSubspace = tauFixedSubspace`)
- `lemma_4_3_simultaneous_automorphy` (CM Galois H' ⊇ P, unramified upstairs,
  propagation of cuspidal realization along a finite sequence of supplied implications)
- `theorem_4_1_brauer_local_sign`
- `theorem_4_1_laplace_linear_moment`
- `theorem_4_1_abel_laplace_pole_exclusion`
- `theorem_4_1_hadamard_boundary_nonvanishing`
- `theorem_4_1_completed_grh` (integrating the abstract finite-group `GalH'` Brauer character
  virtual-dimension identity and `fixedField` laws (Galois interpretation external), Lemma 4.3, Theorem 3.4,
  Corollary 2.3 orbit reindexing, ordinary-zeta Hadamard transferred via `Γ_F`, open-strip-only
  ERH, entire-unit reflection factor `ε_F` (discriminant-power formula is an arithmetic specialization), meromorphic identity-theorem extension of
  `hEulerLocalRatio` from `Re u > 1` to `Re u > 1 / 2`, critical-line `B_ext := continuedQuotient / q`
  Abel--Laplace pole exclusion, and entire `toMeromorphicNFOn` continued quotient)
-/

public section

open scoped BigOperators Topology
open Filter MeasureTheory Set
open RMSatoTate.Defs

namespace RMSatoTate.Proofs

/-! ### Helper for meromorphic order of analytic nonvanishing functions -/

private lemma analyticAt_ne_zero_meromorphicOrderAt_eq_zero {f : ℂ → ℂ} {u : ℂ}
    (hf : AnalyticAt ℂ f u) (hne : f u ≠ 0) :
    meromorphicOrderAt f u = (0 : WithTop ℤ) := by
  change meromorphicOrderAt f u = ((0 : ℤ) : WithTop ℤ)
  rw [meromorphicOrderAt_eq_int_iff hf.meromorphicAt]
  exact ⟨f, hf, hne, Filter.Eventually.of_forall fun z => by simp⟩

/-! ### Remark 4.2: Separated Gal(P'/F) -> Gal(P/F) Artin + quadratic-character pairing -/

private lemma int_unit_even_pow (u : ℤˣ) {m : ℕ} (hm : Even m) :
    ((u : ℤ) ^ m : ℤ) = 1 := by
  rcases hm with ⟨k, rfl⟩
  have hSq : (u : ℤ) ^ 2 = 1 := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num
  calc
    (u : ℤ) ^ (k + k) = (u : ℤ) ^ (2 * k) := by rw [two_mul]
    _ = ((u : ℤ) ^ 2) ^ k := by rw [pow_mul]
    _ = 1 ^ k := by rw [hSq]
    _ = 1 := one_pow k

theorem remark_4_2_explicit_poles_proof (P : PairRepresentationData) :
    P.invariantDim = remark42Formula P ∧
    (Even P.scope.m → P.twistHomSubspace = P.tauFixedSubspace ∧ P.twistHomDim = P.tauFixedDim) ∧
    (Odd (P.scope.weight : ℤ) → P.invariantDim = 0) := by
  have hEvenSub : Even P.scope.m →
      P.twistHomSubspace = P.tauFixedSubspace ∧ P.twistHomDim = P.tauFixedDim := by
    intro hm
    have hSub : P.twistHomSubspace = P.tauFixedSubspace := by
      ext v
      change (∀ g' : P.GalP', P.τ_P (P.resP g') v = (((P.δ g' : ℤ) ^ P.scope.m : ℤ) : ℂ) • v) ↔
        (∀ g : P.GalP, P.τ_P g v = v)
      constructor
      · intro h g
        rcases P.hResSurj g with ⟨g', hg'⟩
        have hg := h g'
        rw [hg', int_unit_even_pow (P.δ g') hm] at hg
        simpa using hg
      · intro h g'
        rw [int_unit_even_pow (P.δ g') hm]
        simpa using h (P.resP g')
    refine ⟨hSub, ?_⟩
    unfold PairRepresentationData.twistHomDim PairRepresentationData.tauFixedDim
    rw [hSub]
  refine ⟨?_, hEvenSub, ?_⟩
  · unfold PairRepresentationData.invariantDim PairRepresentationData.connectedPairingDim
      remark42Formula
    by_cases h00 : P.scope.m = 0 ∧ P.scope.n = 0
    · have hCond : P.scope.m = P.scope.n ∧ (P.scope.m = 0 ∨ P.isQuadTwist) :=
        ⟨h00.1.trans h00.2.symm, Or.inl h00.1⟩
      have hEven0 : Even P.scope.m := by rw [h00.1]; exact ⟨0, rfl⟩
      rw [ite_eq_left_iff.mpr (fun h => absurd hCond h),
          ite_eq_left_iff.mpr (fun h => absurd h00 h),
          one_mul, (hEvenSub hEven0).2]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h h00)]
      by_cases hTw : P.scope.m = P.scope.n ∧ 0 < P.scope.m ∧ P.isQuadTwist
      · have hCond : P.scope.m = P.scope.n ∧ (P.scope.m = 0 ∨ P.isQuadTwist) :=
          ⟨hTw.1, Or.inr hTw.2.2⟩
        rw [ite_eq_left_iff.mpr (fun h => absurd hCond h),
            ite_eq_left_iff.mpr (fun h => absurd hTw h), one_mul]
      · have hNotCond : ¬ (P.scope.m = P.scope.n ∧ (P.scope.m = 0 ∨ P.isQuadTwist)) := by
          intro ⟨hEq, hOr⟩
          rcases hOr with hm0 | hQ
          · exact h00 ⟨hm0, hEq.symm.trans hm0⟩
          · have hPos : 0 < P.scope.m := by
              by_contra hLe
              have hm0 : P.scope.m = 0 := by omega
              exact h00 ⟨hm0, hEq.symm.trans hm0⟩
            exact hTw ⟨hEq, hPos, hQ⟩
        rw [ite_eq_right_iff.mpr (fun h => absurd h hNotCond),
            ite_eq_right_iff.mpr (fun h => absurd h hTw), zero_mul]
  · intro hOdd
    unfold PairRepresentationData.invariantDim PairRepresentationData.connectedPairingDim
    have hNe : P.scope.m ≠ P.scope.n := by
      intro hEq
      have hEven : Even (P.scope.weight : ℤ) := by
        refine ⟨(P.scope.m : ℤ), ?_⟩
        unfold CompletedPairScope.weight
        rw [hEq]; push_cast; ring
      exact (Int.not_even_iff_odd.mpr hOdd) hEven
    have hNotCond : ¬ (P.scope.m = P.scope.n ∧ (P.scope.m = 0 ∨ P.isQuadTwist)) :=
      fun h => hNe h.1
    rw [ite_eq_right_iff.mpr (fun h => absurd h hNotCond), zero_mul]

/-! ### Lemma 4.3: Propagation from the top realization by supplied implications along a finite sequence -/

theorem lemma_4_3_simultaneous_automorphy_proof (S : SimultaneousAutomorphyContext) :
    S.subField S.fieldP S.fieldH' ∧
    S.sigOf S.fieldH' = .cm ∧
    S.isGaloisOverQ S.fieldH' ∧
    S.unramifiedIn S.p₁ S.fieldH' ∧
    S.unramifiedIn S.p₂ S.fieldH' ∧
    S.splitsInBNor S.p₁ ∧
    S.splitsInBNor S.p₂ ∧
    (∀ K, S.subField S.fieldF K → S.subField K S.fieldH' → S.isSolvableBelow K →
      S.hasCuspidalRealization K) := by
  have hPH' : S.subField S.fieldP S.fieldH' := S.hSubTrans S.hPY S.hYH'
  have hSp₁ : S.splitsInBNor S.p₁ := S.hSplitToNormal S.p₁ S.hp₁_prime S.hSplit₁
  have hSp₂ : S.splitsInBNor S.p₂ := S.hSplitToNormal S.p₂ S.hp₂_prime S.hSplit₂
  have hUnram₁ : S.unramifiedIn S.p₁ S.fieldH' := S.hUnramUpstairs S.p₁ S.hUnramY₁ hSp₁
  have hUnram₂ : S.unramifiedIn S.p₂ S.fieldH' := S.hUnramUpstairs S.p₂ S.hUnramY₂ hSp₂
  have hTop : S.hasCuspidalRealization S.fieldH' :=
    S.hTopAutomorphy S.hH'CM S.hp₁_prime S.hp₂_prime S.hp_distinct
      hUnram₁ hUnram₂ hSp₁ hSp₂
  refine ⟨hPH', S.hH'CM, S.hH'Galois, hUnram₁, hUnram₂, hSp₁, hSp₂, ?_⟩
  intro K hFK hKH hSolv
  have hChain : ∀ idx (hLe : idx ≤ S.solvableDepth K),
      S.hasCuspidalRealization (S.chainAt K hFK hKH hSolv ⟨idx, Nat.lt_succ_of_le hLe⟩) := by
    intro idx
    induction idx with
    | zero =>
      intro _
      rw [S.hChainStart K hFK hKH hSolv]
      exact hTop
    | succ k ih =>
      intro hk
      exact S.hCyclicStep K hFK hKH hSolv k (Nat.lt_of_succ_le hk) (ih (Nat.le_of_succ_le hk))
  have hEnd := hChain (S.solvableDepth K) le_rfl
  rwa [S.hChainEnd K hFK hKH hSolv] at hEnd

/-! ### Theorem 4.1 companions: Brauer local sign & Laplace moment -/

theorem theorem_4_1_brauer_local_sign_proof (f r : ℕ) (hf : 1 ≤ f) :
    ((-1 : ℂ) ^ ((f - 1) * r)) * ((-1 : ℂ) ^ (f * r)) = (-1 : ℂ) ^ r := by
  rw [← pow_add]
  have hExp : (f - 1) * r + f * r = 2 * ((f - 1) * r) + r := by
    have hf' : f = (f - 1) + 1 := (Nat.sub_add_cancel hf).symm
    conv_lhs => rhs; rw [hf']
    ring
  rw [hExp, pow_add, pow_mul]
  norm_num

private lemma hasDerivAt_laplace_antideriv (z : ℝ) (hz : 0 < z) (X : ℝ) :
    HasDerivAt (fun x : ℝ => -Real.exp (-z * x) * (z * x + 1) / z ^ 2)
      (Real.exp (-z * X) * X) X := by
  have hz_ne : z ≠ 0 := ne_of_gt hz
  have h1 : HasDerivAt (fun x : ℝ => -z * x) (-z) X := by
    simpa using (hasDerivAt_id X).const_mul (-z)
  have h2 : HasDerivAt (fun x : ℝ => Real.exp (-z * x)) (Real.exp (-z * X) * (-z)) X := h1.exp
  have h3 : HasDerivAt (fun x : ℝ => -Real.exp (-z * x)) (-(Real.exp (-z * X) * (-z))) X := h2.neg
  have h4 : HasDerivAt (fun x : ℝ => z * x + 1) z X := by
    simpa using ((hasDerivAt_id X).const_mul z).add_const (1 : ℝ)
  have h5 := (h3.mul h4).div_const (z ^ 2)
  convert h5 using 1
  field_simp [hz_ne]
  ring

private lemma tendsto_laplace_antideriv_atTop (z : ℝ) (hz : 0 < z) :
    Tendsto (fun x : ℝ => -Real.exp (-z * x) * (z * x + 1) / z ^ 2) atTop (nhds 0) := by
  have hExp : Tendsto (fun x : ℝ => Real.exp (-z * x)) atTop (nhds 0) := by
    have hNeg : Tendsto (fun x : ℝ => -z * x) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hz) tendsto_id
    exact Real.tendsto_exp_atBot.comp hNeg
  have hXExp : Tendsto (fun x : ℝ => (z * x) * Real.exp (-(z * x))) atTop (nhds 0) := by
    have hBase : Tendsto (fun y : ℝ => y ^ 1 * Real.exp (-y)) atTop (nhds 0) :=
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have hMul : Tendsto (fun x : ℝ => z * x) atTop atTop :=
      Tendsto.const_mul_atTop hz tendsto_id
    simpa [Function.comp_def, pow_one] using hBase.comp hMul
  have hComb :
      Tendsto (fun x : ℝ => -((z * x) * Real.exp (-(z * x)) + Real.exp (-z * x)) / z ^ 2)
        atTop (nhds (-((0 : ℝ) + 0) / z ^ 2)) :=
    ((hXExp.add hExp).neg).div_const (z ^ 2)
  have hEq :
      (fun x : ℝ => -Real.exp (-z * x) * (z * x + 1) / z ^ 2) =
      (fun x : ℝ => -((z * x) * Real.exp (-(z * x)) + Real.exp (-z * x)) / z ^ 2) := by
    funext x
    have hNeg : -(z * x) = -z * x := by ring
    rw [hNeg]; ring
  rw [hEq]
  simpa using hComb

private lemma integrableOn_exp_neg_mul_id (z : ℝ) (hz : 0 < z) :
    IntegrableOn (fun X : ℝ => Real.exp (-z * X) * X) (Ioi (0 : ℝ)) := by
  have hNonneg : ∀ X ∈ Ioi (0 : ℝ), 0 ≤ Real.exp (-z * X) * X :=
    fun X hX => mul_nonneg (Real.exp_pos _).le (le_of_lt hX)
  have hDeriv : ∀ X ∈ Ioi (0 : ℝ),
      HasDerivAt (fun x : ℝ => -Real.exp (-z * x) * (z * x + 1) / z ^ 2)
        (Real.exp (-z * X) * X) X :=
    fun X _ => hasDerivAt_laplace_antideriv z hz X
  have hCont : ContinuousWithinAt (fun x : ℝ => -Real.exp (-z * x) * (z * x + 1) / z ^ 2)
      (Ici 0) 0 :=
    (hasDerivAt_laplace_antideriv z hz 0).continuousAt.continuousWithinAt
  exact integrableOn_Ioi_deriv_of_nonneg hCont hDeriv hNonneg (tendsto_laplace_antideriv_atTop z hz)

theorem theorem_4_1_laplace_linear_moment_proof (z : ℝ) (hz : 0 < z) :
    z ^ 2 * ∫ X in Set.Ioi (0 : ℝ), Real.exp (-z * X) * X = 1 := by
  have hNonneg : ∀ X ∈ Ioi (0 : ℝ), 0 ≤ Real.exp (-z * X) * X :=
    fun X hX => mul_nonneg (Real.exp_pos _).le (le_of_lt hX)
  have hDeriv : ∀ X ∈ Ioi (0 : ℝ),
      HasDerivAt (fun x : ℝ => -Real.exp (-z * x) * (z * x + 1) / z ^ 2)
        (Real.exp (-z * X) * X) X :=
    fun X _ => hasDerivAt_laplace_antideriv z hz X
  have hCont : ContinuousWithinAt (fun x : ℝ => -Real.exp (-z * x) * (z * x + 1) / z ^ 2)
      (Ici 0) 0 :=
    (hasDerivAt_laplace_antideriv z hz 0).continuousAt.continuousWithinAt
  have hInt :
      ∫ X in Set.Ioi (0 : ℝ), Real.exp (-z * X) * X =
        0 - (-Real.exp (-z * 0) * (z * 0 + 1) / z ^ 2) :=
    integral_Ioi_of_hasDerivAt_of_nonneg hCont hDeriv hNonneg (tendsto_laplace_antideriv_atTop z hz)
  rw [hInt]
  have hz_ne : z ≠ 0 := ne_of_gt hz
  field_simp [hz_ne]
  norm_num

/-! ### Theorem 4.1 companion: Abel--Laplace critical-line pole exclusion -/

theorem theorem_4_1_abel_laplace_pole_exclusion_proof (A : AbelLaplaceContext) :
    (0 : WithTop ℤ) ≤ meromorphicOrderAt A.C ((1 : ℂ) / 2 + (A.α : ℂ) * Complex.I) := by
  set u₀ : ℂ := (1 : ℂ) / 2 + (A.α : ℂ) * Complex.I
  by_contra hNotNonneg
  push Not at hNotNonneg
  rcases WithTop.ne_top_iff_exists.mp A.hC_ne_top with ⟨n, hn⟩
  have hn_neg : n < 0 := by
    have : (n : WithTop ℤ) < (0 : WithTop ℤ) := by rw [hn]; exact hNotNonneg
    exact WithTop.coe_lt_coe.mp this
  set k : ℕ := (-n).toNat
  have hk_pos : 1 ≤ k := by omega
  have hn_eq : n = -(k : ℤ) := by omega
  rcases A.hLocalUnit with ⟨q, hq_ana, hq_ne, hCqB⟩
  have hq_mero : MeromorphicAt q u₀ := hq_ana.meromorphicAt
  have hq_ord : meromorphicOrderAt q u₀ = (0 : WithTop ℤ) :=
    analyticAt_ne_zero_meromorphicOrderAt_eq_zero hq_ana hq_ne
  have hB_eq_inv : (fun u => (q u)⁻¹ * A.C u) =ᶠ[nhdsWithin u₀ {u₀}ᶜ] A.B := by
    have hq_ev_ne : ∀ᶠ u in nhdsWithin u₀ {u₀}ᶜ, q u ≠ 0 :=
      (hq_ana.continuousAt.eventually_ne hq_ne).filter_mono nhdsWithin_le_nhds
    filter_upwards [hCqB, hq_ev_ne] with u hu hqu
    rw [hu, inv_mul_cancel_left₀ hqu]
  have hB_mero : MeromorphicAt A.B u₀ :=
    (hq_mero.inv.mul A.hC_mero).congr hB_eq_inv
  have hB_ord : meromorphicOrderAt A.B u₀ = (-(k : ℤ) : WithTop ℤ) := by
    have hC_eq_mul : meromorphicOrderAt A.C u₀ = meromorphicOrderAt q u₀ + meromorphicOrderAt A.B u₀ := by
      have hCon : meromorphicOrderAt A.C u₀ = meromorphicOrderAt (q * A.B) u₀ :=
        meromorphicOrderAt_congr hCqB
      rw [hCon, meromorphicOrderAt_mul hq_mero hB_mero]
    rw [← hn, hn_eq, hq_ord, zero_add] at hC_eq_mul
    exact hC_eq_mul.symm
  rcases (meromorphicOrderAt_eq_int_iff hB_mero).mp hB_ord with ⟨g, hg_ana, hg_ne, hB_fac⟩
  have hPath0 : Tendsto (fun z : ℝ => u₀ + (z : ℂ)) (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds u₀) := by
    have hC : Continuous (fun z : ℝ => u₀ + (z : ℂ)) :=
      continuous_const.add Complex.continuous_ofReal
    have h0 : u₀ + ((0 : ℝ) : ℂ) = u₀ := by simp
    simpa [h0] using (hC.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hPathNe : Tendsto (fun z : ℝ => u₀ + (z : ℂ)) (nhdsWithin (0 : ℝ) (Ioi 0)) (nhdsWithin u₀ {u₀}ᶜ) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hPath0, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    simp only [mem_compl_iff, mem_singleton_iff]
    intro hEq
    have hz0 : (z : ℂ) = 0 := by linear_combination hEq
    exact ne_of_gt (mem_Ioi.mp hz) (Complex.ofReal_eq_zero.mp hz0)
  have hRealLogDeriv :
      ∀ᶠ z : ℝ in nhdsWithin (0 : ℝ) (Ioi 0),
        (-(deriv A.B (u₀ + (z : ℂ)) / A.B (u₀ + (z : ℂ)))).re =
        (k : ℝ) / z - (deriv g (u₀ + (z : ℂ)) / g (u₀ + (z : ℂ))).re := by
    have hg_ev_ana : ∀ᶠ u in nhds u₀, AnalyticAt ℂ g u := hg_ana.eventually_analyticAt
    have hg_ev_ne : ∀ᶠ u in nhds u₀, g u ≠ 0 := hg_ana.continuousAt.eventually_ne hg_ne
    have hB_ev_eq : ∀ᶠ u in nhdsWithin u₀ {u₀}ᶜ,
        A.B =ᶠ[nhds u] (fun w => (w - u₀) ^ (-(k : ℤ)) * g w) := by
      rcases eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hB_fac) with ⟨U, hU_sub, hU_open, hu₀U⟩
      rw [eventually_nhdsWithin_iff, eventually_nhds_iff]
      refine ⟨U, ?_, hU_open, hu₀U⟩
      intro u huU hu_ne
      have hOpen : IsOpen (U ∩ {u₀}ᶜ) := hU_open.inter isOpen_compl_singleton
      have huMem : u ∈ U ∩ {u₀}ᶜ := ⟨huU, hu_ne⟩
      refine Filter.eventually_of_mem (hOpen.mem_nhds huMem) fun w hw => by
        simpa [smul_eq_mul] using hU_sub w hw.1 hw.2
    have hEv := hPathNe.eventually (hB_ev_eq.and
      ((hg_ev_ana.and hg_ev_ne).filter_mono nhdsWithin_le_nhds))
    filter_upwards [self_mem_nhdsWithin, hEv] with z hz ⟨hB_nhds, hg_u_ana, hg_u_ne⟩
    have hz_pos : 0 < z := mem_Ioi.mp hz
    have hz_c_ne : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hz_pos)
    have hSub : (u₀ + (z : ℂ)) - u₀ = (z : ℂ) := by ring
    have hPow : HasDerivAt (fun w : ℂ => (w - u₀) ^ (-(k : ℤ)))
        ((-(k : ℤ) : ℂ) * (z : ℂ) ^ (-(k : ℤ) - 1)) (u₀ + (z : ℂ)) := by
      have hId : HasDerivAt (fun w : ℂ => w - u₀) 1 (u₀ + (z : ℂ)) :=
        (hasDerivAt_id _).sub_const u₀
      have hPowBase :=
        hasDerivAt_zpow (-(k : ℤ)) (u₀ + (z : ℂ) - u₀) (Or.inl (by rw [hSub]; exact hz_c_ne))
      have hComp := hPowBase.comp (u₀ + (z : ℂ)) hId
      change HasDerivAt (fun w : ℂ => (w - u₀) ^ (-(k : ℤ))) _ (u₀ + (z : ℂ)) at hComp
      simpa [hSub] using hComp
    have hG : HasDerivAt g (deriv g (u₀ + (z : ℂ))) (u₀ + (z : ℂ)) :=
      hg_u_ana.differentiableAt.hasDerivAt
    have hProd : HasDerivAt (fun w : ℂ => (w - u₀) ^ (-(k : ℤ)) * g w)
        (((-(k : ℤ) : ℂ) * (z : ℂ) ^ (-(k : ℤ) - 1)) * g (u₀ + (z : ℂ)) +
          (u₀ + (z : ℂ) - u₀) ^ (-(k : ℤ)) * deriv g (u₀ + (z : ℂ))) (u₀ + (z : ℂ)) :=
      hPow.mul hG
    have hDerivB : deriv A.B (u₀ + (z : ℂ)) =
        ((-(k : ℤ) : ℂ) * (z : ℂ) ^ (-(k : ℤ) - 1)) * g (u₀ + (z : ℂ)) +
          (z : ℂ) ^ (-(k : ℤ)) * deriv g (u₀ + (z : ℂ)) := by
      rw [hB_nhds.deriv_eq, hProd.deriv, hSub]
    have hValB : A.B (u₀ + (z : ℂ)) = (z : ℂ) ^ (-(k : ℤ)) * g (u₀ + (z : ℂ)) := by
      simpa [hSub] using hB_nhds.self_of_nhds
    have hZpowNe : (z : ℂ) ^ (-(k : ℤ)) ≠ 0 := zpow_ne_zero _ hz_c_ne
    have hRatio :
        -(deriv A.B (u₀ + (z : ℂ)) / A.B (u₀ + (z : ℂ))) =
        (k : ℂ) / (z : ℂ) - deriv g (u₀ + (z : ℂ)) / g (u₀ + (z : ℂ)) := by
      rw [hDerivB, hValB]
      have hPowRel : (z : ℂ) ^ (-(k : ℤ) - 1) = (z : ℂ) ^ (-(k : ℤ)) * (z : ℂ)⁻¹ := by
        rw [zpow_sub₀ hz_c_ne, zpow_one, div_eq_mul_inv]
      rw [hPowRel]
      push_cast
      field_simp [hz_c_ne, hZpowNe, hg_u_ne]
      ring
    rw [hRatio, Complex.sub_re]
    have hKzRe : ((k : ℂ) / (z : ℂ)).re = (k : ℝ) / z := by
      have : (k : ℂ) / (z : ℂ) = (((k : ℝ) / z : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.ofReal_re]
    rw [hKzRe]
  have hUpper : ∀ z : ℝ, 0 < z →
      (-(deriv A.B (u₀ + (z : ℂ)) / A.B (u₀ + (z : ℂ)))).re ≤ A.K := by
    intro z hz
    have hReorder : u₀ + (z : ℂ) = (1 : ℂ) / 2 + (z : ℂ) + (A.α : ℂ) * Complex.I := by
      dsimp [u₀]; ring
    rw [hReorder, A.hLaplace z hz]
    have hIntK : IntegrableOn (fun X : ℝ => Real.exp (-z * X) * (A.K * X)) (Ioi (0 : ℝ)) := by
      have hEq : (fun X : ℝ => Real.exp (-z * X) * (A.K * X)) =
          (fun X : ℝ => A.K * (Real.exp (-z * X) * X)) := by funext X; ring
      rw [hEq]
      exact (integrableOn_exp_neg_mul_id z hz).const_mul A.K
    have hMono :
        ∫ X in Ioi (0 : ℝ), Real.exp (-z * X) * (A.P X).re ≤
        ∫ X in Ioi (0 : ℝ), Real.exp (-z * X) * (A.K * X) := by
      refine setIntegral_mono_on (A.hP_integrable z hz) hIntK measurableSet_Ioi ?_
      intro X hX
      exact mul_le_mul_of_nonneg_left (A.hP_upper X (le_of_lt hX)) (Real.exp_pos _).le
    have hRHS :
        z ^ 2 * ∫ X in Ioi (0 : ℝ), Real.exp (-z * X) * (A.K * X) = A.K := by
      have hPull :
          ∫ X in Ioi (0 : ℝ), Real.exp (-z * X) * (A.K * X) =
          A.K * ∫ X in Ioi (0 : ℝ), Real.exp (-z * X) * X := by
        have hEq : (fun X : ℝ => Real.exp (-z * X) * (A.K * X)) =
            (fun X : ℝ => A.K * (Real.exp (-z * X) * X)) := by funext X; ring
        rw [hEq, integral_const_mul]
      rw [hPull]
      calc
        z ^ 2 * (A.K * ∫ X in Ioi (0 : ℝ), Real.exp (-z * X) * X)
            = A.K * (z ^ 2 * ∫ X in Ioi (0 : ℝ), Real.exp (-z * X) * X) := by ring
        _ = A.K * 1 := by rw [theorem_4_1_laplace_linear_moment_proof z hz]
        _ = A.K := mul_one A.K
    calc
      z ^ 2 * ∫ X in Ioi (0 : ℝ), Real.exp (-z * X) * (A.P X).re
          ≤ z ^ 2 * ∫ X in Ioi (0 : ℝ), Real.exp (-z * X) * (A.K * X) :=
            mul_le_mul_of_nonneg_left hMono (sq_nonneg z)
      _ = A.K := hRHS
  set L : ℝ := (deriv g u₀ / g u₀).re
  have hGLim : Tendsto (fun z : ℝ => (deriv g (u₀ + (z : ℂ)) / g (u₀ + (z : ℂ))).re)
      (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds L) := by
    have hContG : ContinuousAt (fun w : ℂ => (deriv g w / g w).re) u₀ :=
      Complex.continuous_re.continuousAt.comp
        (hg_ana.deriv.continuousAt.div hg_ana.continuousAt hg_ne)
    exact hContG.tendsto.comp hPath0
  have hDivTop : Tendsto (fun z : ℝ => (k : ℝ) / z) (nhdsWithin (0 : ℝ) (Ioi 0)) atTop := by
    have hk_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
    simpa [div_eq_mul_inv] using
      Filter.Tendsto.const_mul_atTop hk_r tendsto_inv_nhdsGT_zero
  have hEvGLt : ∀ᶠ z : ℝ in nhdsWithin (0 : ℝ) (Ioi 0),
      (deriv g (u₀ + (z : ℂ)) / g (u₀ + (z : ℂ))).re < L + 1 :=
    hGLim.eventually (Iio_mem_nhds (by linarith))
  have hEvDivGt : ∀ᶠ z : ℝ in nhdsWithin (0 : ℝ) (Ioi 0),
      A.K + L + 1 < (k : ℝ) / z :=
    hDivTop.eventually (eventually_gt_atTop (A.K + L + 1))
  have hEvFalse : ∀ᶠ z : ℝ in nhdsWithin (0 : ℝ) (Ioi 0), False := by
    filter_upwards [self_mem_nhdsWithin, hRealLogDeriv, hEvGLt, hEvDivGt] with z hz hEq hGL hDG
    have hLe := hUpper z (mem_Ioi.mp hz)
    rw [hEq] at hLe
    linarith
  exact (nhdsWithin_Ioi_neBot (le_refl (0 : ℝ))).ne
    (Filter.eventually_false_iff_eq_bot.mp hEvFalse)

/-! ### Theorem 4.1 companion: Hadamard--de la Vallee Poussin boundary nonvanishing -/

theorem theorem_4_1_hadamard_boundary_nonvanishing_proof (x : ℝ) (H : HadamardBoundaryContext) :
    0 ≤ 3 + 4 * Real.cos x + Real.cos (2 * x) ∧
    H.ζ (1 + (H.t : ℂ) * Complex.I) ≠ 0 := by
  constructor
  · rw [Real.cos_two_mul]
    nlinarith [sq_nonneg (1 + Real.cos x)]
  · intro hZero
    rcases (meromorphicOrderAt_eq_int_iff H.hMero1).mp H.hSimplePole1 with
      ⟨h₁, hh₁_ana, _, hζ_pole⟩
    have hDerivT : HasDerivAt (fun σ : ℝ => H.ζ ((σ : ℂ) + (H.t : ℂ) * Complex.I))
        (deriv H.ζ (1 + (H.t : ℂ) * Complex.I)) 1 := by
      have hLine : HasDerivAt (fun σ : ℝ => (σ : ℂ) + (H.t : ℂ) * Complex.I) (1 : ℂ) 1 := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := (1 : ℝ))).add_const ((H.t : ℂ) * Complex.I)
      have hF : HasFDerivAt (fun σ : ℝ => H.ζ ((σ : ℂ) + (H.t : ℂ) * Complex.I))
          ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv H.ζ (1 + (H.t : ℂ) * Complex.I))).restrictScalars ℝ |>.comp
            (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (1 : ℂ))) 1 := by
        have hF1 : HasFDerivAt H.ζ
            (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv H.ζ (1 + (H.t : ℂ) * Complex.I)))
            ((1 : ℂ) + (H.t : ℂ) * Complex.I) :=
          (H.hAnalyticT.differentiableAt.hasDerivAt).hasFDerivAt
        exact (hF1.restrictScalars ℝ).comp (1 : ℝ) hLine.hasFDerivAt
      simpa using hF.hasDerivAt
    have hSlopeT : Tendsto (fun σ : ℝ => ((σ - 1 : ℝ) : ℂ)⁻¹ * H.ζ ((σ : ℂ) + (H.t : ℂ) * Complex.I))
        (nhdsWithin (1 : ℝ) (Ioi 1)) (nhds (deriv H.ζ (1 + (H.t : ℂ) * Complex.I))) := by
      have hSlope := hasDerivAt_iff_tendsto_slope.mp hDerivT
      have hMono := hSlope.mono_left (nhdsWithin_mono 1 (fun σ (hσ : (1 : ℝ) < σ) => ne_of_gt hσ))
      refine hMono.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with σ hσ
      simp [slope, hZero, Complex.real_smul]
    have hPath1 : Tendsto (fun σ : ℝ => (σ : ℂ)) (nhdsWithin (1 : ℝ) (Ioi 1)) (nhds (1 : ℂ)) := by
      have h1 : ((1 : ℝ) : ℂ) = (1 : ℂ) := by simp
      simpa [h1] using (Complex.continuous_ofReal.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hPath : Tendsto (fun σ : ℝ => (σ : ℂ)) (nhdsWithin (1 : ℝ) (Ioi 1)) (nhdsWithin 1 {1}ᶜ) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨hPath1, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with σ hσ
      simp only [mem_compl_iff, mem_singleton_iff]
      intro hEq
      have hσ_gt : 1 < σ := mem_Ioi.mp hσ
      have hEqR : σ = 1 := Complex.ofReal_injective (by simpa using hEq)
      linarith
    have hTend1 : Tendsto (fun σ : ℝ => ((σ - 1 : ℝ) : ℂ) * H.ζ (σ : ℂ))
        (nhdsWithin (1 : ℝ) (Ioi 1)) (nhds (h₁ 1)) := by
      have hH₁Lim : Tendsto (fun σ : ℝ => h₁ (σ : ℂ)) (nhdsWithin (1 : ℝ) (Ioi 1)) (nhds (h₁ 1)) :=
        hh₁_ana.continuousAt.tendsto.comp hPath1
      refine hH₁Lim.congr' ?_
      filter_upwards [self_mem_nhdsWithin, hPath.eventually hζ_pole] with σ hσ hEq
      have hσ_gt : 1 < σ := mem_Ioi.mp hσ
      rw [hEq]
      have hne : ((σ : ℂ) - 1) ≠ 0 := by
        intro h0
        have hSubEq : (σ : ℂ) = ((1 : ℝ) : ℂ) := by simpa using sub_eq_zero.mp h0
        have hEqR : σ = 1 := Complex.ofReal_injective hSubEq
        linarith
      have hCast : ((σ - 1 : ℝ) : ℂ) = (σ : ℂ) - 1 := by push_cast; rfl
      rw [hCast, zpow_neg_one, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    have hTend2T : Tendsto (fun σ : ℝ => H.ζ ((σ : ℂ) + (2 * H.t : ℂ) * Complex.I))
        (nhdsWithin (1 : ℝ) (Ioi 1)) (nhds (H.ζ (1 + (2 * H.t : ℂ) * Complex.I))) := by
      have hPath2 : Tendsto (fun σ : ℝ => (σ : ℂ) + (2 * H.t : ℂ) * Complex.I)
          (nhdsWithin (1 : ℝ) (Ioi 1)) (nhds (1 + (2 * H.t : ℂ) * Complex.I)) := by
        have hC : Continuous (fun σ : ℝ => (σ : ℂ) + (2 * H.t : ℂ) * Complex.I) :=
          Complex.continuous_ofReal.add continuous_const
        have h1 : ((1 : ℝ) : ℂ) + (2 * H.t : ℂ) * Complex.I = 1 + (2 * H.t : ℂ) * Complex.I := by simp
        simpa [h1] using (hC.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      exact H.hAnalytic2T.continuousAt.tendsto.comp hPath2
    have hTendSub : Tendsto (fun σ : ℝ => σ - 1) (nhdsWithin (1 : ℝ) (Ioi 1)) (nhds 0) := by
      have hC : Continuous (fun σ : ℝ => σ - 1) := continuous_id.sub continuous_const
      have h0 : (1 : ℝ) - 1 = 0 := by norm_num
      simpa [h0] using (hC.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hProdZero :
        Tendsto (fun σ : ℝ =>
          ‖H.ζ (σ : ℂ)‖ ^ 3 * ‖H.ζ ((σ : ℂ) + (H.t : ℂ) * Complex.I)‖ ^ 4 *
          ‖H.ζ ((σ : ℂ) + (2 * H.t : ℂ) * Complex.I)‖)
          (nhdsWithin (1 : ℝ) (Ioi 1)) (nhds 0) := by
      have hBig :
          Tendsto (fun σ : ℝ =>
            (σ - 1) *
            (‖((σ - 1 : ℝ) : ℂ) * H.ζ (σ : ℂ)‖ ^ 3 *
             ‖((σ - 1 : ℝ) : ℂ)⁻¹ * H.ζ ((σ : ℂ) + (H.t : ℂ) * Complex.I)‖ ^ 4 *
             ‖H.ζ ((σ : ℂ) + (2 * H.t : ℂ) * Complex.I)‖))
            (nhdsWithin (1 : ℝ) (Ioi 1))
            (nhds (0 * (‖h₁ 1‖ ^ 3 * ‖deriv H.ζ (1 + (H.t : ℂ) * Complex.I)‖ ^ 4 *
              ‖H.ζ (1 + (2 * H.t : ℂ) * Complex.I)‖))) :=
        hTendSub.mul ((((hTend1.norm.pow 3).mul (hSlopeT.norm.pow 4)).mul hTend2T.norm))
      rw [zero_mul] at hBig
      refine hBig.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with σ hσ
      have hPos : 0 < σ - 1 := sub_pos.mpr (mem_Ioi.mp hσ)
      have hNe : σ - 1 ≠ 0 := ne_of_gt hPos
      simp only [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hPos]
      field_simp [hNe]
    have hEvLt : ∀ᶠ σ : ℝ in nhdsWithin (1 : ℝ) (Ioi 1),
        ‖H.ζ (σ : ℂ)‖ ^ 3 * ‖H.ζ ((σ : ℂ) + (H.t : ℂ) * Complex.I)‖ ^ 4 *
        ‖H.ζ ((σ : ℂ) + (2 * H.t : ℂ) * Complex.I)‖ < 1 :=
      hProdZero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
    have hEvFalse : ∀ᶠ σ : ℝ in nhdsWithin (1 : ℝ) (Ioi 1), False := by
      filter_upwards [H.hTrigIneq, hEvLt] with σ hGe hLt
      linarith
    exact (nhdsWithin_Ioi_neBot (le_refl (1 : ℝ))).ne
      (Filter.eventually_false_iff_eq_bot.mp hEvFalse)

/-! ### Orbit reindexing helper for placeFejerRamp ∅ = induced.fejerRamp -/

private lemma placeFejerRamp_empty_eq_induced (F : FieldPrimeContext) (α X : ℝ) :
    F.placeFejerRamp ∅ α X = F.induced.fejerRamp α X := by
  unfold FieldPrimeContext.placeFejerRamp PrimeEstimateContext.fejerRamp canonicalFejerRamp
  refine Finset.sum_congr rfl fun p hp => ?_
  have hPPrime : Nat.Prime p := (Finset.mem_filter.mp hp).2.1
  have hPRet : F.induced.isRetainedPrime p := (Finset.mem_filter.mp hp).2.2
  set M : ℕ := ⌊X / Real.log 2⌋₊ + 1
  have hSwap :
      ∑ m ∈ Finset.Icc 1 M,
        (if (m : ℝ) * Real.log (p : ℝ) < X then
          (((X - (m : ℝ) * Real.log (p : ℝ)) * Real.log (p : ℝ) : ℝ) : ℂ) *
            F.induced.b p m *
            Complex.exp (-((1 : ℂ) / 2 + (α : ℂ) * Complex.I) *
              (((m : ℝ) * Real.log (p : ℝ) : ℝ) : ℂ))
        else 0)
      =
      ∑ v ∈ F.placesAbove p,
        ∑ m ∈ Finset.Icc 1 M,
          if F.resDeg v ∣ m ∧ (m : ℝ) * Real.log (p : ℝ) < X then
            (((X - (m : ℝ) * Real.log (p : ℝ)) * ((F.resDeg v : ℝ) * Real.log (p : ℝ)) : ℝ) : ℂ) *
              F.bD v (m / F.resDeg v) *
              Complex.exp (-((1 : ℂ) / 2 + (α : ℂ) * Complex.I) *
                (((m : ℝ) * Real.log (p : ℝ) : ℝ) : ℂ))
          else 0 := by
    calc
      ∑ m ∈ Finset.Icc 1 M,
        (if (m : ℝ) * Real.log (p : ℝ) < X then
          (((X - (m : ℝ) * Real.log (p : ℝ)) * Real.log (p : ℝ) : ℝ) : ℂ) *
            F.induced.b p m *
            Complex.exp (-((1 : ℂ) / 2 + (α : ℂ) * Complex.I) *
              (((m : ℝ) * Real.log (p : ℝ) : ℝ) : ℂ))
        else 0)
          = ∑ m ∈ Finset.Icc 1 M, ∑ v ∈ F.placesAbove p,
              if F.resDeg v ∣ m ∧ (m : ℝ) * Real.log (p : ℝ) < X then
                (((X - (m : ℝ) * Real.log (p : ℝ)) * ((F.resDeg v : ℝ) * Real.log (p : ℝ)) : ℝ) : ℂ) *
                  F.bD v (m / F.resDeg v) *
                  Complex.exp (-((1 : ℂ) / 2 + (α : ℂ) * Complex.I) *
                    (((m : ℝ) * Real.log (p : ℝ) : ℝ) : ℂ))
              else 0 := by
            refine Finset.sum_congr rfl fun m hm => ?_
            have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
            rw [F.hInducedOrbit p hPPrime hPRet m hm1]
            by_cases hLt : (m : ℝ) * Real.log (p : ℝ) < X
            · simp only [hLt, and_true, ↓reduceIte, Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun v _ => ?_
              by_cases hDiv : F.resDeg v ∣ m
              · simp only [hDiv, ↓reduceIte]
                push_cast; ring
              · simp [hDiv]
            · simp [hLt]
      _ = _ := Finset.sum_comm
  rw [hSwap]
  have hFilt : (F.placesAbove p).filter (fun v => v ∉ (∅ : Finset F.Place)) = F.placesAbove p := by
    simp
  rw [hFilt]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hfPos : 1 ≤ F.resDeg v := F.hResDegPos v
  have hLogPow : Real.log ((p ^ F.resDeg v : ℕ) : ℝ) = (F.resDeg v : ℝ) * Real.log (p : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
  symm
  rw [← Finset.sum_filter (p := fun m => F.resDeg v ∣ m ∧ (m : ℝ) * Real.log (p : ℝ) < X)]
  symm
  rw [← Finset.sum_filter (p := fun j => j * F.resDeg v ≤ M ∧ (j : ℝ) * Real.log ((p ^ F.resDeg v : ℕ) : ℝ) < X)]
  refine Finset.sum_nbij (fun j => j * F.resDeg v) ?_ ?_ ?_ ?_
  · intro j hj
    rcases Finset.mem_filter.mp hj with ⟨hjIcc, hLeM, hLt⟩
    rcases Finset.mem_Icc.mp hjIcc with ⟨hj1, _⟩
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by nlinarith, hLeM⟩, dvd_mul_left _ _, ?_⟩
    rw [hLogPow] at hLt
    push_cast
    linarith
  · intro j₁ _ j₂ _ hEq
    exact Nat.eq_of_mul_eq_mul_right (by omega) hEq
  · intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hmIcc, hDiv, hLt⟩
    rcases Finset.mem_Icc.mp hmIcc with ⟨hm1, hmM⟩
    rcases hDiv with ⟨j, rfl⟩
    refine ⟨j, ?_, mul_comm j (F.resDeg v)⟩
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
    have hj1 : 1 ≤ j := by
      by_contra h0
      have : j = 0 := by omega
      subst this; omega
    have hjM : j ≤ M := le_trans (Nat.le_mul_of_pos_left j (by omega)) hmM
    refine ⟨⟨hj1, hjM⟩, by rwa [mul_comm], ?_⟩
    rw [hLogPow]
    push_cast at hLt ⊢
    linarith
  · intro j _
    have hDivEq : j * F.resDeg v / F.resDeg v = j := Nat.mul_div_cancel j (by omega)
    rw [hDivEq, hLogPow]
    push_cast
    ring_nf

/-! ### Signed Brauer product helpers -/

private lemma holomorphicUnitOn_zpow {f : ℂ → ℂ} {U : Set ℂ} (hf : HolomorphicUnitOn f U) (n : ℤ) :
    HolomorphicUnitOn (fun u => (f u) ^ n) U := by
  refine ⟨?_, fun u hu => zpow_ne_zero n (hf.2 u hu)⟩
  cases n with
  | ofNat k =>
    have hPow : DifferentiableOn ℂ (fun u => f u ^ k) U := hf.1.pow k
    simpa [zpow_natCast] using hPow
  | negSucc k =>
    have hInv : DifferentiableOn ℂ (fun u => ((f u) ^ (k + 1))⁻¹) U :=
      (hf.1.pow (k + 1)).inv (fun u hu => pow_ne_zero (k + 1) (hf.2 u hu))
    simpa [zpow_negSucc] using hInv

private lemma brauer_meromorphic_and_funceq
    {R : PairRepresentationData} {A : SimultaneousAutomorphyContext}
    (B : BrauerProductData R A) :
    MeromorphicOn B.Λ Set.univ ∧
    MeromorphicOn B.Λ_dual Set.univ ∧
    HolomorphicUnitOn B.ε Set.univ ∧
    ∀ u : ℂ, B.Λ u = B.ε u * B.Λ_dual (1 - u) := by
  have hAuto := (lemma_4_3_simultaneous_automorphy_proof A).2.2.2.2.2.2.2
  have hCusp : ∀ b, A.hasCuspidalRealization (B.fixedField (B.subJ b)) := fun b =>
    hAuto (B.fixedField (B.subJ b))
      (B.hFixedTop ▸ B.hFixedAnti (le_top : B.subJ b ≤ ⊤))
      (B.hFixedBot ▸ B.hFixedAnti (bot_le : ⊥ ≤ B.subJ b))
      (B.hSolv b)
  have hMero : MeromorphicOn B.Λ Set.univ := by
    unfold BrauerProductData.Λ
    exact MeromorphicOn.fun_prod fun b _ => (B.hFactorMero b (hCusp b)).zpow (B.d b)
  have hDualMero : MeromorphicOn B.Λ_dual Set.univ := by
    unfold BrauerProductData.Λ_dual
    exact MeromorphicOn.fun_prod fun b _ => (B.hFactorDualMero b (hCusp b)).zpow (B.d b)
  have hEpsUnit : HolomorphicUnitOn B.ε Set.univ := by
    unfold BrauerProductData.ε
    refine ⟨?_, ?_⟩
    · exact DifferentiableOn.fun_finsetProd fun b _ =>
        (holomorphicUnitOn_zpow (B.hFactorEpsUnit b (hCusp b)) (B.d b)).1
    · intro u hu
      exact Finset.prod_ne_zero_iff.mpr fun b _ =>
        zpow_ne_zero (B.d b) ((B.hFactorEpsUnit b (hCusp b)).2 u hu)
  have hFE : ∀ u : ℂ, B.Λ u = B.ε u * B.Λ_dual (1 - u) := by
    intro u
    unfold BrauerProductData.Λ BrauerProductData.ε BrauerProductData.Λ_dual
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun b _ => ?_
    rw [B.hFactorFuncEq b (hCusp b) u, mul_zpow]
  exact ⟨hMero, hDualMero, hEpsUnit, hFE⟩

/-! ### Theorem 4.1: Full completed L-function holomorphy, exact poles, and GRH -/

private lemma isOpen_halfPlaneGt (σ : ℝ) : IsOpen (HalfPlaneGt σ) :=
  isOpen_lt continuous_const Complex.continuous_re

private lemma meromorphicOrderAt_comp_one_sub {f : ℂ → ℂ} (u : ℂ) :
    meromorphicOrderAt (fun z : ℂ => f (1 - z)) u = meromorphicOrderAt f (1 - u) := by
  have hAna : AnalyticAt ℂ (fun z : ℂ => 1 - z) u :=
    analyticAt_const.sub analyticAt_id
  have hDeriv : deriv (fun z : ℂ => 1 - z) u = -1 := by
    have hD : HasDerivAt (fun z : ℂ => (1 : ℂ) - z) (0 - 1) u :=
      (hasDerivAt_const u (1 : ℂ)).sub (hasDerivAt_id u)
    rw [hD.deriv]; norm_num
  have hDerivNe : deriv (fun z : ℂ => 1 - z) u ≠ 0 := by rw [hDeriv]; norm_num
  change meromorphicOrderAt (f ∘ fun z : ℂ => 1 - z) u = meromorphicOrderAt f (1 - u)
  exact meromorphicOrderAt_comp_of_deriv_ne_zero hAna hDerivNe

theorem theorem_4_1_completed_grh_proof (C : CompletedLFunctionContext) :
    (Module.finrank ℂ C.rep.V_tau : ℂ) =
      ∑ b : Fin C.brauer.numFactors,
        (C.brauer.d b : ℂ) *
          ((Fintype.card C.brauer.GalH' : ℂ) / (Fintype.card (C.brauer.subJ b) : ℂ)) ∧
    MeromorphicOn C.brauer.Λ Set.univ ∧
    HolomorphicUnitOn C.brauer.ε Set.univ ∧
    (∀ u : ℂ, C.brauer.Λ u = C.brauer.ε u * C.brauer.Λ_dual (1 - u)) ∧
    Differentiable ℂ C.continuedQuotient ∧
    (∀ u : ℂ, u.re ≠ (1 : ℝ) / 2 → C.continuedQuotient u ≠ 0) ∧
    (∀ u : ℂ, C.brauer.Λ =ᶠ[nhdsWithin u {u}ᶜ]
      fun z => C.continuedQuotient z * (C.Λ_F z) ^ C.rep.invariantDim) ∧
    meromorphicOrderAt C.brauer.Λ 0 = -(C.rep.invariantDim : ℤ) ∧
    meromorphicOrderAt C.brauer.Λ 1 = -(C.rep.invariantDim : ℤ) ∧
    (∀ u : ℂ, u ≠ 0 → u ≠ 1 → (0 : WithTop ℤ) ≤ meromorphicOrderAt C.brauer.Λ u) ∧
    (∀ u : ℂ, (0 : WithTop ℤ) < meromorphicOrderAt C.brauer.Λ u → u.re = (1 : ℝ) / 2) ∧
    (∀ s : ℂ,
      (0 : WithTop ℤ) < meromorphicOrderAt
        (fun z => C.brauer.Λ (z - (C.rep.scope.weight : ℂ) / 2)) s →
      s.re = ((C.rep.scope.weight : ℝ) + 1) / 2) := by
  have hBrauerDim :
      (Module.finrank ℂ C.rep.V_tau : ℂ) =
        ∑ b : Fin C.brauer.numFactors,
          (C.brauer.d b : ℂ) *
            ((Fintype.card C.brauer.GalH' : ℂ) / (Fintype.card (C.brauer.subJ b) : ℂ)) := by
    have hAt1 := C.brauer.hBrauerChar 1
    have hTau1 : C.rep.τ_P (C.brauer.resH' 1) = LinearMap.id := by
      rw [map_one]
      exact LinearMap.ext C.rep.hTauOne
    rw [hTau1, LinearMap.trace_id] at hAt1
    rw [hAt1]
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    have hSum1 :
        (∑ x : C.brauer.GalH',
          if h : x⁻¹ * 1 * x ∈ C.brauer.subJ b then
            (C.brauer.charJ b ⟨x⁻¹ * 1 * x, h⟩ : ℂ)
          else 0) = (Fintype.card C.brauer.GalH' : ℂ) := by
      have hEach : ∀ x : C.brauer.GalH',
          (if h : x⁻¹ * 1 * x ∈ C.brauer.subJ b then
            (C.brauer.charJ b ⟨x⁻¹ * 1 * x, h⟩ : ℂ)
          else 0) = 1 := by
        intro x
        have hEq1 : x⁻¹ * 1 * x = (1 : C.brauer.GalH') := by group
        have hMem : x⁻¹ * 1 * x ∈ C.brauer.subJ b := hEq1.symm ▸ (C.brauer.subJ b).one_mem
        rw [dite_eq_left hMem]
        have hSubEq : (⟨x⁻¹ * 1 * x, hMem⟩ : C.brauer.subJ b) = 1 := Subtype.ext hEq1
        rw [hSubEq, map_one, Units.val_one]
      rw [Finset.sum_congr rfl (fun x _ => hEach x)]
      simp
    rw [hSum1, div_eq_inv_mul]
  rcases brauer_meromorphic_and_funceq C.brauer with ⟨hΛ_mero, hΛ_dual_mero, hε_unit, hFuncEq⟩
  have hB_unit : HolomorphicUnitOn C.comp.normalizedUnit (HalfPlaneGt ((1 : ℝ) / 2)) :=
    (theorem_3_4_pure_tensor_comparison_proof C.comp).2.2.2.1
  have hB_dual_unit : HolomorphicUnitOn C.comp_dual.normalizedUnit (HalfPlaneGt ((1 : ℝ) / 2)) :=
    (theorem_3_4_pure_tensor_comparison_proof C.comp_dual).2.2.2.1
  have hZetaPole1 : meromorphicOrderAt C.Λ_F 1 = (-1 : ℤ) := by
    have h1Pos : (1 : ℂ) ∈ HalfPlaneGt 0 := by show (0 : ℝ) < (1 : ℂ).re; norm_num
    have hΓ_ana : AnalyticAt ℂ C.Γ_F 1 := C.hΓ_F_unit.1.analyticAt ((isOpen_halfPlaneGt 0).mem_nhds h1Pos)
    have hΓ_ne : C.Γ_F 1 ≠ 0 := C.hΓ_F_unit.2 1 h1Pos
    have hEq1 : C.Λ_F =ᶠ[nhdsWithin 1 {1}ᶜ] (C.Γ_F * C.ζ_F) :=
      Filter.eventually_of_mem (nhdsWithin_le_nhds ((isOpen_halfPlaneGt 0).mem_nhds h1Pos))
        fun z hz => C.hΛ_F_eq_Γζ z hz
    rw [meromorphicOrderAt_congr hEq1,
        meromorphicOrderAt_mul hΓ_ana.meromorphicAt (C.hζ_F_mero 1 (mem_univ 1)),
        analyticAt_ne_zero_meromorphicOrderAt_eq_zero hΓ_ana hΓ_ne, zero_add, C.hZetaOrdPole1]
  have hZetaReflOrd : ∀ u : ℂ, meromorphicOrderAt C.Λ_F u = meromorphicOrderAt C.Λ_F (1 - u) := by
    intro u
    have hεF_ana : AnalyticAt ℂ C.ε_F u := C.hε_F_unit.1.analyticAt (isOpen_univ.mem_nhds (mem_univ u))
    have hεF_ne : C.ε_F u ≠ 0 := C.hε_F_unit.2 u (mem_univ u)
    have hEq : C.Λ_F = fun z => C.ε_F z * C.Λ_F (1 - z) := funext C.hZetaFuncEq
    conv_lhs => rw [hEq]
    have hReflMero : MeromorphicAt (fun z => C.Λ_F (1 - z)) u :=
      (C.hΛ_F_mero (1 - u) (mem_univ _)).comp_analyticAt (analyticAt_const.sub analyticAt_id)
    change meromorphicOrderAt (C.ε_F * fun z => C.Λ_F (1 - z)) u = _
    rw [meromorphicOrderAt_mul hεF_ana.meromorphicAt hReflMero,
        analyticAt_ne_zero_meromorphicOrderAt_eq_zero hεF_ana hεF_ne, zero_add,
        meromorphicOrderAt_comp_one_sub u]
  have hZetaPole0 : meromorphicOrderAt C.Λ_F 0 = (-1 : ℤ) := by
    rw [hZetaReflOrd 0]; simpa using hZetaPole1
  have hZetaNoOtherPoles : ∀ u : ℂ, u ≠ 0 → u ≠ 1 → (0 : WithTop ℤ) ≤ meromorphicOrderAt C.Λ_F u := by
    intro u h0 h1
    by_cases hGe : (1 : ℝ) / 2 ≤ u.re
    · exact C.hZetaNoOtherPolesRight u hGe h1
    · push Not at hGe
      rw [hZetaReflOrd u]
      have h1uGe : (1 : ℝ) / 2 ≤ (1 - u).re := by simp; linarith
      have h1uNe1 : 1 - u ≠ 1 := by intro hEq; exact h0 (by linear_combination -hEq)
      exact C.hZetaNoOtherPolesRight (1 - u) h1uGe h1uNe1
  have hZetaBoundaryOrd : ∀ t : ℝ, t ≠ 0 → meromorphicOrderAt C.Λ_F (1 + (t : ℂ) * Complex.I) = (0 : WithTop ℤ) := by
    intro t ht
    set u_t : ℂ := 1 + (t : ℂ) * Complex.I
    have hutPos : u_t ∈ HalfPlaneGt 0 := by show (0 : ℝ) < u_t.re; norm_num [u_t]
    let hHad : HadamardBoundaryContext :=
      { ζ := C.ζ_F
        t := t
        ht := ht
        hMero1 := C.hζ_F_mero 1 (mem_univ 1)
        hSimplePole1 := C.hZetaOrdPole1
        hAnalyticT := C.hZetaOrdAnalyticBoundary t ht
        hAnalytic2T := by
          have h2t : 2 * t ≠ 0 := mul_ne_zero (by norm_num) ht
          simpa [Complex.ofReal_mul] using C.hZetaOrdAnalyticBoundary (2 * t) h2t
        hTrigIneq := C.hZetaOrdTrigIneq t ht }
    have hOrdNe : C.ζ_F u_t ≠ 0 :=
      (theorem_4_1_hadamard_boundary_nonvanishing_proof 0 hHad).2
    have hΓ_ana : AnalyticAt ℂ C.Γ_F u_t := C.hΓ_F_unit.1.analyticAt ((isOpen_halfPlaneGt 0).mem_nhds hutPos)
    have hΓ_ne : C.Γ_F u_t ≠ 0 := C.hΓ_F_unit.2 u_t hutPos
    have hEqUt : C.Λ_F =ᶠ[nhdsWithin u_t {u_t}ᶜ] (C.Γ_F * C.ζ_F) :=
      Filter.eventually_of_mem (nhdsWithin_le_nhds ((isOpen_halfPlaneGt 0).mem_nhds hutPos))
        fun z hz => C.hΛ_F_eq_Γζ z hz
    rw [meromorphicOrderAt_congr hEqUt,
        meromorphicOrderAt_mul hΓ_ana.meromorphicAt (C.hZetaOrdAnalyticBoundary t ht).meromorphicAt,
        analyticAt_ne_zero_meromorphicOrderAt_eq_zero hΓ_ana hΓ_ne,
        analyticAt_ne_zero_meromorphicOrderAt_eq_zero (C.hZetaOrdAnalyticBoundary t ht) hOrdNe,
        zero_add]
  have hZetaGRH : ∀ u : ℂ, (0 : WithTop ℤ) < meromorphicOrderAt C.Λ_F u → u.re = (1 : ℝ) / 2 := by
    intro u hPos
    by_cases hGt1 : 1 < u.re
    · rw [C.hZetaRightUnit u hGt1] at hPos; exact absurd hPos (lt_irrefl _)
    · by_cases hEq1 : u.re = 1
      · by_cases hIm0 : u.im = 0
        · have hu1 : u = 1 := Complex.ext (by simpa using hEq1) (by simpa using hIm0)
          rw [hu1, hZetaPole1] at hPos
          have : (0 : ℤ) < -1 := WithTop.coe_lt_coe.mp hPos; omega
        · have huEq : u = 1 + (u.im : ℂ) * Complex.I := Complex.ext (by simp [hEq1]) (by simp)
          rw [huEq, hZetaBoundaryOrd u.im hIm0] at hPos; exact absurd hPos (lt_irrefl _)
      · by_cases hPos0 : 0 < u.re
        · exact C.hZetaOpenStripGRH u hPos0 (lt_of_le_of_ne (not_lt.mp hGt1) hEq1) hPos
        · rw [hZetaReflOrd u] at hPos
          have h1uGe1 : 1 ≤ (1 - u).re := by simp; linarith
          rcases lt_or_eq_of_le h1uGe1 with h1uGt1 | h1uEq1
          · rw [C.hZetaRightUnit (1 - u) h1uGt1] at hPos; exact absurd hPos (lt_irrefl _)
          · by_cases hIm0 : (1 - u).im = 0
            · have h1u1 : 1 - u = 1 := Complex.ext (by simpa using h1uEq1.symm) (by simpa using hIm0)
              rw [h1u1, hZetaPole1] at hPos
              have : (0 : ℤ) < -1 := WithTop.coe_lt_coe.mp hPos; omega
            · have h1uEq : 1 - u = 1 + ((1 - u).im : ℂ) * Complex.I :=
                Complex.ext (by simp [← h1uEq1]) (by simp)
              rw [h1uEq, hZetaBoundaryOrd (1 - u).im hIm0] at hPos; exact absurd hPos (lt_irrefl _)
  set e := C.rep.invariantDim
  have hQ_mero : MeromorphicOn C.rawQuotient Set.univ := hΛ_mero.div (C.hΛ_F_mero.pow e)
  have hQ_dual_mero : MeromorphicOn (fun z => C.brauer.Λ_dual z / (C.Λ_F z) ^ e) Set.univ :=
    hΛ_dual_mero.div (C.hΛ_F_mero.pow e)
  have hGerm_qB_gt : ∀ u ∈ HalfPlaneGt ((1 : ℝ) / 2),
      C.rawQuotient =ᶠ[nhdsWithin u {u}ᶜ] (fun z => C.q z * C.comp.normalizedUnit z) := by
    intro u hu
    let Dfun : ℂ → ℂ := fun z => C.rawQuotient z - C.q z * C.comp.normalizedUnit z
    have hq_mero : MeromorphicOn C.q (HalfPlaneGt ((1 : ℝ) / 2)) := fun z hz =>
      (C.hq_unit.1.analyticAt ((isOpen_halfPlaneGt 0).mem_nhds (by show (0 : ℝ) < z.re; linarith [show (1 : ℝ) / 2 < z.re from hz]))).meromorphicAt
    have hB_mero : MeromorphicOn C.comp.normalizedUnit (HalfPlaneGt ((1 : ℝ) / 2)) := fun z hz =>
      (hB_unit.1.analyticAt ((isOpen_halfPlaneGt _).mem_nhds hz)).meromorphicAt
    have hQ_mero_half : MeromorphicOn C.rawQuotient (HalfPlaneGt ((1 : ℝ) / 2)) :=
      fun z _ => hQ_mero z (mem_univ z)
    have hDMero : MeromorphicOn Dfun (HalfPlaneGt ((1 : ℝ) / 2)) :=
      hQ_mero_half.sub (hq_mero.mul hB_mero)
    have hDAt2 : meromorphicOrderAt Dfun (2 : ℂ) = ⊤ := by
      rw [meromorphicOrderAt_eq_top_iff]
      have hMem2 : (2 : ℂ) ∈ HalfPlaneGt 1 := by show (1 : ℝ) < (2 : ℂ).re; norm_num
      refine Filter.eventually_of_mem (nhdsWithin_le_nhds ((isOpen_halfPlaneGt 1).mem_nhds hMem2)) fun z hz => ?_
      dsimp [Dfun, CompletedLFunctionContext.rawQuotient]
      rw [C.hEulerLocalRatio z hz, sub_self]
    have h2Mem : (2 : ℂ) ∈ HalfPlaneGt ((1 : ℝ) / 2) := by show (1 : ℝ) / 2 < (2 : ℂ).re; norm_num
    have hTopU : meromorphicOrderAt Dfun u = ⊤ :=
      hDMero.meromorphicOrderAt_eq_top_of_isPreconnected (isPreconnected_halfPlaneGt _) h2Mem hu hDAt2
    filter_upwards [meromorphicOrderAt_eq_top_iff.mp hTopU] with z hz
    exact sub_eq_zero.mp hz
  have hGerm_dual_qB_gt : ∀ u ∈ HalfPlaneGt ((1 : ℝ) / 2),
      (fun z => C.brauer.Λ_dual z / (C.Λ_F z) ^ e) =ᶠ[nhdsWithin u {u}ᶜ]
        (fun z => C.q_dual z * C.comp_dual.normalizedUnit z) := by
    intro u hu
    let Dfun : ℂ → ℂ := fun z =>
      C.brauer.Λ_dual z / (C.Λ_F z) ^ e - C.q_dual z * C.comp_dual.normalizedUnit z
    have hqD_mero : MeromorphicOn C.q_dual (HalfPlaneGt ((1 : ℝ) / 2)) := fun z hz =>
      (C.hq_dual_unit.1.analyticAt ((isOpen_halfPlaneGt 0).mem_nhds (by show (0 : ℝ) < z.re; linarith [show (1 : ℝ) / 2 < z.re from hz]))).meromorphicAt
    have hBD_mero : MeromorphicOn C.comp_dual.normalizedUnit (HalfPlaneGt ((1 : ℝ) / 2)) := fun z hz =>
      (hB_dual_unit.1.analyticAt ((isOpen_halfPlaneGt _).mem_nhds hz)).meromorphicAt
    have hQD_mero_half : MeromorphicOn (fun z => C.brauer.Λ_dual z / (C.Λ_F z) ^ e)
        (HalfPlaneGt ((1 : ℝ) / 2)) :=
      fun z _ => hQ_dual_mero z (mem_univ z)
    have hDMero : MeromorphicOn Dfun (HalfPlaneGt ((1 : ℝ) / 2)) :=
      hQD_mero_half.sub (hqD_mero.mul hBD_mero)
    have hDAt2 : meromorphicOrderAt Dfun (2 : ℂ) = ⊤ := by
      rw [meromorphicOrderAt_eq_top_iff]
      have hMem2 : (2 : ℂ) ∈ HalfPlaneGt 1 := by show (1 : ℝ) < (2 : ℂ).re; norm_num
      refine Filter.eventually_of_mem (nhdsWithin_le_nhds ((isOpen_halfPlaneGt 1).mem_nhds hMem2)) fun z hz => ?_
      dsimp [Dfun]
      rw [C.hEulerLocalRatioDual z hz, sub_self]
    have h2Mem : (2 : ℂ) ∈ HalfPlaneGt ((1 : ℝ) / 2) := by show (1 : ℝ) / 2 < (2 : ℂ).re; norm_num
    have hTopU : meromorphicOrderAt Dfun u = ⊤ :=
      hDMero.meromorphicOrderAt_eq_top_of_isPreconnected (isPreconnected_halfPlaneGt _) h2Mem hu hDAt2
    filter_upwards [meromorphicOrderAt_eq_top_iff.mp hTopU] with z hz
    exact sub_eq_zero.mp hz
  have hGt_unit : ∀ u : ℂ, (1 : ℝ) / 2 < u.re → meromorphicOrderAt C.rawQuotient u = (0 : WithTop ℤ) := by
    intro u hu
    have hu0 : u ∈ HalfPlaneGt 0 := by show (0 : ℝ) < u.re; linarith
    have hq_ana : AnalyticAt ℂ C.q u := C.hq_unit.1.analyticAt ((isOpen_halfPlaneGt 0).mem_nhds hu0)
    have hB_ana : AnalyticAt ℂ C.comp.normalizedUnit u := hB_unit.1.analyticAt ((isOpen_halfPlaneGt _).mem_nhds hu)
    have hProd_ana : AnalyticAt ℂ (fun z => C.q z * C.comp.normalizedUnit z) u := hq_ana.mul hB_ana
    have hProd_ne : C.q u * C.comp.normalizedUnit u ≠ 0 := mul_ne_zero (C.hq_unit.2 u hu0) (hB_unit.2 u hu)
    have hCon : meromorphicOrderAt C.rawQuotient u = meromorphicOrderAt (fun z => C.q z * C.comp.normalizedUnit z) u :=
      meromorphicOrderAt_congr (hGerm_qB_gt u hu)
    rw [hCon]
    exact analyticAt_ne_zero_meromorphicOrderAt_eq_zero hProd_ana hProd_ne
  have hLt_unit : ∀ u : ℂ, u.re < (1 : ℝ) / 2 → meromorphicOrderAt C.rawQuotient u = (0 : WithTop ℤ) := by
    intro u hu
    have h1uGt : (1 : ℝ) / 2 < (1 - u).re := by simp; linarith
    have h1u0 : 1 - u ∈ HalfPlaneGt 0 := by show (0 : ℝ) < (1 - u).re; linarith
    have hReflPath : Tendsto (fun z : ℂ => 1 - z) (nhdsWithin u {u}ᶜ) (nhdsWithin (1 - u) {1 - u}ᶜ) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨((continuous_const.sub continuous_id).continuousAt (x := u)).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with z hz
      simp only [mem_compl_iff, mem_singleton_iff] at hz ⊢
      intro hEq; exact hz (by linear_combination -hEq)
    have hDualGerm : (fun z => C.brauer.Λ_dual (1 - z) / (C.Λ_F (1 - z)) ^ e) =ᶠ[nhdsWithin u {u}ᶜ]
        (fun z => C.q_dual (1 - z) * C.comp_dual.normalizedUnit (1 - z)) :=
      hReflPath.eventually (hGerm_dual_qB_gt (1 - u) h1uGt)
    have hGermLt : C.rawQuotient =ᶠ[nhdsWithin u {u}ᶜ]
        (fun z => (C.brauer.ε z / (C.ε_F z) ^ e) * (C.q_dual (1 - z) * C.comp_dual.normalizedUnit (1 - z))) := by
      filter_upwards [hDualGerm] with z hz
      show C.brauer.Λ z / (C.Λ_F z) ^ e =
        (C.brauer.ε z / (C.ε_F z) ^ e) * (C.q_dual (1 - z) * C.comp_dual.normalizedUnit (1 - z))
      rw [hFuncEq z, C.hZetaFuncEq z, mul_pow, mul_div_mul_comm, hz]
    have hε_ana : AnalyticAt ℂ C.brauer.ε u := hε_unit.1.analyticAt (isOpen_univ.mem_nhds (mem_univ u))
    have hεF_ana : AnalyticAt ℂ C.ε_F u := C.hε_F_unit.1.analyticAt (isOpen_univ.mem_nhds (mem_univ u))
    have hεF_pow_ne : (C.ε_F u) ^ e ≠ 0 := pow_ne_zero e (C.hε_F_unit.2 u (mem_univ u))
    have hReflAna : AnalyticAt ℂ (fun z : ℂ => 1 - z) u := analyticAt_const.sub analyticAt_id
    have hqD_ana : AnalyticAt ℂ (fun z => C.q_dual (1 - z)) u :=
      (C.hq_dual_unit.1.analyticAt ((isOpen_halfPlaneGt 0).mem_nhds h1u0)).comp hReflAna
    have hBD_ana : AnalyticAt ℂ (fun z => C.comp_dual.normalizedUnit (1 - z)) u :=
      (hB_dual_unit.1.analyticAt ((isOpen_halfPlaneGt _).mem_nhds h1uGt)).comp hReflAna
    have hAllAna : AnalyticAt ℂ
        (fun z => (C.brauer.ε z / (C.ε_F z) ^ e) * (C.q_dual (1 - z) * C.comp_dual.normalizedUnit (1 - z))) u :=
      (hε_ana.div (hεF_ana.pow e) hεF_pow_ne).mul (hqD_ana.mul hBD_ana)
    have hAllNe : (C.brauer.ε u / (C.ε_F u) ^ e) * (C.q_dual (1 - u) * C.comp_dual.normalizedUnit (1 - u)) ≠ 0 :=
      mul_ne_zero (div_ne_zero (hε_unit.2 u (mem_univ u)) hεF_pow_ne)
        (mul_ne_zero (C.hq_dual_unit.2 (1 - u) h1u0) (hB_dual_unit.2 (1 - u) h1uGt))
    rw [meromorphicOrderAt_congr hGermLt]
    exact analyticAt_ne_zero_meromorphicOrderAt_eq_zero hAllAna hAllNe
  have hOffLine : ∀ u : ℂ, u.re ≠ (1 : ℝ) / 2 → meromorphicOrderAt C.rawQuotient u = (0 : WithTop ℤ) := by
    intro u hu
    rcases lt_or_gt_of_ne hu with hlt | hgt
    · exact hLt_unit u hlt
    · exact hGt_unit u hgt
  have hNFOn : MeromorphicNFOn C.continuedQuotient Set.univ :=
    meromorphicNFOn_toMeromorphicNFOn C.rawQuotient Set.univ
  have hContEqRaw : ∀ u : ℂ, C.continuedQuotient =ᶠ[nhdsWithin u {u}ᶜ] C.rawQuotient :=
    fun u => hQ_mero.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ u)
  have hContEqQB_gt : ∀ u ∈ HalfPlaneGt ((1 : ℝ) / 2),
      C.continuedQuotient u = C.q u * C.comp.normalizedUnit u := by
    intro u hu
    have hu0 : u ∈ HalfPlaneGt 0 := by show (0 : ℝ) < u.re; linarith [show (1 : ℝ) / 2 < u.re from hu]
    have hProdAna : AnalyticAt ℂ (fun z => C.q z * C.comp.normalizedUnit z) u :=
      (C.hq_unit.1.analyticAt ((isOpen_halfPlaneGt 0).mem_nhds hu0)).mul
        (hB_unit.1.analyticAt ((isOpen_halfPlaneGt _).mem_nhds hu))
    have hNFProd : toMeromorphicNFAt (fun z => C.q z * C.comp.normalizedUnit z) u =
        fun z => C.q z * C.comp.normalizedUnit z :=
      toMeromorphicNFAt_eq_self.mpr hProdAna.meromorphicNFAt
    have hCon := toMeromorphicNFAt_eventuallyEq_nhds_congr (hGerm_qB_gt u hu)
    rw [hNFProd] at hCon
    change toMeromorphicNFOn C.rawQuotient Set.univ u = C.q u * C.comp.normalizedUnit u
    rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hQ_mero (mem_univ u)]
    exact hCon.self_of_nhds
  let B_ext : ℂ → ℂ := fun z => C.continuedQuotient z / C.q z
  have hBextEqOnGt : ∀ u ∈ HalfPlaneGt ((1 : ℝ) / 2), B_ext u = C.comp.normalizedUnit u := by
    intro u hu
    have hu0 : u ∈ HalfPlaneGt 0 := by show (0 : ℝ) < u.re; linarith [show (1 : ℝ) / 2 < u.re from hu]
    dsimp [B_ext]
    rw [hContEqQB_gt u hu, mul_div_cancel_left₀ _ (C.hq_unit.2 u hu0)]
  have hQ_ne_top : ∀ u : ℂ, meromorphicOrderAt C.rawQuotient u ≠ ⊤ := by
    intro u
    have hAt2 : meromorphicOrderAt C.rawQuotient (2 : ℂ) ≠ ⊤ := by
      rw [hGt_unit 2 (by norm_num)]; exact WithTop.coe_ne_top
    exact hQ_mero.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (mem_univ (2 : ℂ)) (mem_univ u) hAt2
  rcases primeEstimate_fejer_bound C.comp.complementField.induced with ⟨C_U, _, hCU_ind⟩
  have hCU_bound : ∀ α : ℝ, ∀ X : ℝ, 1 ≤ X →
      (C.comp.complementField.placeFejerRamp ∅ α X).re ≤ C_U * X * Real.log (2 + |α|) := by
    intro α X hX
    rw [placeFejerRamp_empty_eq_induced C.comp.complementField α X]
    exact hCU_ind α X hX
  have hQ_nonneg : ∀ u : ℂ, (0 : WithTop ℤ) ≤ meromorphicOrderAt C.rawQuotient u := by
    intro u
    by_cases hLine : u.re = (1 : ℝ) / 2
    · have hu_eq : u = (1 : ℂ) / 2 + (u.im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [hLine]
      rw [hu_eq]
      set u₀ : ℂ := (1 : ℂ) / 2 + (u.im : ℂ) * Complex.I
      have hMem : u₀ ∈ HalfPlaneGt 0 := by
        show (0 : ℝ) < u₀.re; norm_num [u₀]
      have hq_ana : AnalyticAt ℂ C.q u₀ :=
        C.hq_unit.1.analyticAt ((isOpen_halfPlaneGt 0).mem_nhds hMem)
      have hq_ne : C.q u₀ ≠ 0 := C.hq_unit.2 u₀ hMem
      have hLocalBext : C.rawQuotient =ᶠ[nhdsWithin u₀ {u₀}ᶜ] (fun z => C.q z * B_ext z) := by
        have hq_ev_ne : ∀ᶠ z in nhdsWithin u₀ {u₀}ᶜ, C.q z ≠ 0 :=
          (hq_ana.continuousAt.eventually_ne hq_ne).filter_mono nhdsWithin_le_nhds
        filter_upwards [hContEqRaw u₀, hq_ev_ne] with z hz hqz
        dsimp [B_ext]
        rw [mul_div_cancel₀ _ hqz, hz]
      have hLaplaceBext : ∀ z : ℝ, 0 < z →
          (-(deriv B_ext ((1 : ℂ) / 2 + (z : ℂ) + (u.im : ℂ) * Complex.I) /
            B_ext ((1 : ℂ) / 2 + (z : ℂ) + (u.im : ℂ) * Complex.I))).re =
          z ^ 2 * ∫ X in Set.Ioi (0 : ℝ),
            Real.exp (-z * X) * (C.comp.complementField.placeFejerRamp ∅ u.im X).re := by
        intro z hz
        set w : ℂ := (1 : ℂ) / 2 + (z : ℂ) + (u.im : ℂ) * Complex.I
        have hwGt : w ∈ HalfPlaneGt ((1 : ℝ) / 2) := by
          show (1 : ℝ) / 2 < w.re
          simp only [w, Complex.add_re, Complex.div_ofNat_re, Complex.one_re, Complex.ofReal_re,
            Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
            sub_zero, add_zero]
          linarith
        have hNhds : B_ext =ᶠ[nhds w] C.comp.normalizedUnit :=
          Filter.eventually_of_mem ((isOpen_halfPlaneGt _).mem_nhds hwGt) fun t ht =>
            hBextEqOnGt t ht
        rw [hNhds.deriv_eq, hNhds.self_of_nhds]
        exact C.hFejerLaplace u.im z hz
      rcases C.hFejerSmallX u.im with ⟨C₀, _, hC₀⟩
      let K_α : ℝ := max C₀ (C_U * Real.log (2 + |u.im|))
      have hUpperAll : ∀ X : ℝ, 0 ≤ X →
          (C.comp.complementField.placeFejerRamp ∅ u.im X).re ≤ K_α * X := by
        intro X hX0
        by_cases hX1 : 1 ≤ X
        · have h1 := hCU_bound u.im X hX1
          have h2 : C_U * Real.log (2 + |u.im|) ≤ K_α := le_max_right _ _
          have h3 : C_U * X * Real.log (2 + |u.im|) = (C_U * Real.log (2 + |u.im|)) * X := by ring
          rw [h3] at h1
          exact le_trans h1 (mul_le_mul_of_nonneg_right h2 hX0)
        · have h1 := hC₀ X hX0 (not_le.mp hX1)
          have h2 : C₀ ≤ K_α := le_max_left _ _
          exact le_trans h1 (mul_le_mul_of_nonneg_right h2 hX0)
      let A : AbelLaplaceContext :=
        { C := C.rawQuotient
          B := B_ext
          α := u.im
          P := C.comp.complementField.placeFejerRamp ∅ u.im
          K := K_α
          hC_mero := hQ_mero _ (mem_univ _)
          hC_ne_top := hQ_ne_top _
          hLocalUnit := ⟨C.q, hq_ana, hq_ne, hLocalBext⟩
          hP_integrable := C.hFejerInt u.im
          hP_upper := hUpperAll
          hLaplace := hLaplaceBext }
      exact theorem_4_1_abel_laplace_pole_exclusion_proof A
    · rw [hOffLine u hLine]
  have hContOrd : ∀ u : ℂ, meromorphicOrderAt C.continuedQuotient u = meromorphicOrderAt C.rawQuotient u :=
    fun u => meromorphicOrderAt_congr (hContEqRaw u)
  have hContAna : ∀ u : ℂ, AnalyticAt ℂ C.continuedQuotient u := fun u =>
    ((hNFOn (mem_univ u)).meromorphicOrderAt_nonneg_iff_analyticAt).mp
      (by rw [hContOrd u]; exact hQ_nonneg u)
  have hContEntire : Differentiable ℂ C.continuedQuotient :=
    fun u => (hContAna u).differentiableAt
  have hContOffLineNeZero : ∀ u : ℂ, u.re ≠ (1 : ℝ) / 2 → C.continuedQuotient u ≠ 0 := by
    intro u hu
    have hOrd0 : meromorphicOrderAt C.continuedQuotient u = (0 : WithTop ℤ) := by
      rw [hContOrd u, hOffLine u hu]
    exact ((hNFOn (mem_univ u)).meromorphicOrderAt_eq_zero_iff).mp hOrd0
  have hΛ_germ : ∀ u : ℂ,
      C.brauer.Λ =ᶠ[nhdsWithin u {u}ᶜ] fun z => C.continuedQuotient z * (C.Λ_F z) ^ e := by
    intro u
    have hZetaMero : MeromorphicAt C.Λ_F u := C.hΛ_F_mero u (mem_univ u)
    have hZetaEvNe : ∀ᶠ z in nhdsWithin u {u}ᶜ, C.Λ_F z ≠ 0 :=
      (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hZetaMero).mp (C.hZetaNotIdentZero u)
    filter_upwards [hContEqRaw u, hZetaEvNe] with z hz hZne
    have hPowNe : (C.Λ_F z) ^ e ≠ 0 := pow_ne_zero e hZne
    rw [hz]
    show C.brauer.Λ z = (C.brauer.Λ z / (C.Λ_F z) ^ e) * (C.Λ_F z) ^ e
    rw [div_mul_cancel₀ _ hPowNe]
  have hΛ_ord_add : ∀ u : ℂ,
      meromorphicOrderAt C.brauer.Λ u =
        meromorphicOrderAt C.rawQuotient u + (e : ℤ) * meromorphicOrderAt C.Λ_F u := by
    intro u
    have hZetaMero : MeromorphicAt C.Λ_F u := C.hΛ_F_mero u (mem_univ u)
    have hEq : C.brauer.Λ =ᶠ[nhdsWithin u {u}ᶜ] (C.continuedQuotient * (C.Λ_F ^ e)) := hΛ_germ u
    rw [meromorphicOrderAt_congr hEq,
        meromorphicOrderAt_mul (hContAna u).meromorphicAt (hZetaMero.pow e),
        hContOrd u, meromorphicOrderAt_pow hZetaMero]
    rfl
  have hPole0 : meromorphicOrderAt C.brauer.Λ 0 = -(e : ℤ) := by
    rw [hΛ_ord_add 0, hOffLine 0 (by norm_num), zero_add, hZetaPole0, ← WithTop.coe_mul]
    congr 1; ring
  have hPole1 : meromorphicOrderAt C.brauer.Λ 1 = -(e : ℤ) := by
    rw [hΛ_ord_add 1, hOffLine 1 (by norm_num), zero_add, hZetaPole1, ← WithTop.coe_mul]
    congr 1; ring
  have hNoOtherPoles : ∀ u : ℂ, u ≠ 0 → u ≠ 1 → (0 : WithTop ℤ) ≤ meromorphicOrderAt C.brauer.Λ u := by
    intro u h0 h1
    rw [hΛ_ord_add u]
    have hQ0 : (0 : WithTop ℤ) ≤ meromorphicOrderAt C.rawQuotient u := hQ_nonneg u
    have hZ0 : (0 : WithTop ℤ) ≤ meromorphicOrderAt C.Λ_F u := hZetaNoOtherPoles u h0 h1
    rcases WithTop.ne_top_iff_exists.mp (C.hZetaNotIdentZero u) with ⟨m, hm⟩
    rw [← hm] at hZ0 ⊢
    have hm0 : 0 ≤ m := WithTop.coe_le_coe.mp hZ0
    have hTerm : (0 : WithTop ℤ) ≤ ((e : ℤ) : WithTop ℤ) * (m : WithTop ℤ) := by
      rw [← WithTop.coe_mul]
      exact WithTop.coe_le_coe.mpr (by nlinarith)
    exact add_nonneg hQ0 hTerm
  have hGRH_u : ∀ u : ℂ, (0 : WithTop ℤ) < meromorphicOrderAt C.brauer.Λ u → u.re = (1 : ℝ) / 2 := by
    intro u hPos
    by_contra hNotLine
    rw [hΛ_ord_add u, hOffLine u hNotLine, zero_add] at hPos
    rcases WithTop.ne_top_iff_exists.mp (C.hZetaNotIdentZero u) with ⟨m, hm⟩
    rw [← hm] at hPos
    have hZetaLe : m ≤ 0 := by
      by_contra hGt
      push Not at hGt
      have hZPos : (0 : WithTop ℤ) < meromorphicOrderAt C.Λ_F u := by
        rw [← hm]; exact WithTop.coe_lt_coe.mpr hGt
      exact hNotLine (hZetaGRH u hZPos)
    change (0 : WithTop ℤ) < ((e : ℤ) : WithTop ℤ) * (m : WithTop ℤ) at hPos
    rw [← WithTop.coe_mul] at hPos
    have hLt : (0 : ℤ) < (e : ℤ) * m := WithTop.coe_lt_coe.mp hPos
    have hProdLe : (e : ℤ) * m ≤ 0 := by nlinarith
    omega
  have hGRH_s : ∀ s : ℂ,
      (0 : WithTop ℤ) < meromorphicOrderAt
        (fun z => C.brauer.Λ (z - (C.rep.scope.weight : ℂ) / 2)) s →
      s.re = ((C.rep.scope.weight : ℝ) + 1) / 2 := by
    intro s hPos
    change (0 : WithTop ℤ) <
      meromorphicOrderAt (C.brauer.Λ ∘ fun z => z - (C.rep.scope.weight : ℂ) / 2) s at hPos
    rw [meromorphicOrderAt_comp_sub_const_eq_meromorphicOrderAt] at hPos
    have hRe := hGRH_u (s - (C.rep.scope.weight : ℂ) / 2) hPos
    simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.natCast_re] at hRe
    linarith
  exact ⟨hBrauerDim, hΛ_mero, hε_unit, hFuncEq, hContEntire, hContOffLineNeZero, hΛ_germ,
         hPole0, hPole1, hNoOtherPoles, hGRH_u, hGRH_s⟩

end RMSatoTate.Proofs
