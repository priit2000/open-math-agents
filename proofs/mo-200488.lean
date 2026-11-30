import OMAStatements.S_mo_200488
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.HasLaw
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Martingale.Convergence
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Probability.ProductMeasure
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import Mathlib.Tactic.FunProp

section

namespace OMA.S_mo_200488

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable def amplitude (i : ℕ) : ℝ := 8 * Real.sqrt ((i : ℝ) + 1)

noncomputable def step (i : ℕ) (j : ℕ) : ℝ := if i = j then amplitude i else 0

noncomputable def weight (i : ℕ) : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ (i + 1)

noncomputable def shifted (i : ℕ) : Measure X := gamma.map (fun x : X => x + step i)

noncomputable def positiveMixture : Measure X :=
  (2⁻¹ : ℝ≥0∞) • gamma +
    (2⁻¹ : ℝ≥0∞) • Measure.sum (fun i => weight i • shifted i)

instance gammaProbability : IsProbabilityMeasure gamma := by unfold gamma; infer_instance

theorem amplitude_pos (i : ℕ) : 0 < amplitude i := by unfold amplitude; positivity

theorem tsum_weight : ∑' i, weight i = 1 := by
  simp only [weight, pow_succ, ENNReal.tsum_mul_right, ENNReal.tsum_geometric,
    ENNReal.one_sub_inv_two, inv_inv]
  exact ENNReal.mul_inv_cancel (by norm_num) (by finiteness)

instance shiftedProbability (i : ℕ) : IsProbabilityMeasure (shifted i) :=
  Measure.isProbabilityMeasure_map (by fun_prop)

instance mixtureProbability : IsProbabilityMeasure positiveMixture where
  measure_univ := by
    simp [positiveMixture, Measure.sum_apply, tsum_weight, ENNReal.inv_two_add_inv_two]

private noncomputable abbrev std : Measure ℝ := gaussianReal 0 1

private def overwrite (i : ℕ) (z : X × ℝ) (j : ℕ) : ℝ :=
  if j = i then z.2 else z.1 j

private theorem overwrite_measurable (i : ℕ) : Measurable (overwrite i) := by
  apply measurable_pi_lambda
  intro j
  by_cases h : j = i <;> simp [overwrite, h] <;> fun_prop

/-- Replacing one coordinate with an independent standard Gaussian
preserves product Gaussian measure. Check the equality on finite boxes. -/
private theorem gaussian_resample (i : ℕ) : (gamma.prod std).map (overwrite i) = gamma := by
  apply Measure.eq_infinitePi
  intro s t ht
  have hs : MeasurableSet (Set.pi (s : Set ℕ) t) :=
    MeasurableSet.pi s.finite_toSet.countable (fun j _ => ht j)
  rw [Measure.map_apply (overwrite_measurable i) hs]
  have hp : overwrite i ⁻¹' Set.pi (s : Set ℕ) t =
      Set.pi (↑(s.erase i) : Set ℕ) t ×ˢ (if i ∈ s then t i else Set.univ) := by
    ext z
    change (∀ j ∈ s, (if j = i then z.2 else z.1 j) ∈ t j) ↔
      (∀ j ∈ s.erase i, z.1 j ∈ t j) ∧ z.2 ∈ (if i ∈ s then t i else Set.univ)
    constructor
    · intro h
      refine ⟨fun j hj => ?_, ?_⟩
      · obtain ⟨hne, hjs⟩ := Finset.mem_erase.mp hj
        simpa [hne] using h j hjs
      · by_cases hi : i ∈ s
        · simpa [hi] using h i hi
        · simp [hi]
    · rintro ⟨hrest, hcenter⟩ j hj
      by_cases he : j = i
      · subst j
        simpa [hj] using hcenter
      · simpa [he] using hrest j (Finset.mem_erase.mpr ⟨he, hj⟩)
  rw [hp, Measure.prod_prod, gamma, Measure.infinitePi_pi _ (fun j _ => ht j)]
  by_cases hi : i ∈ s
  · rw [if_pos hi, mul_comm]
    exact Finset.mul_prod_erase s (fun j => std (t j)) hi
  · simp [hi]

/-- Each component of the mixture changes only a single Gaussian marginal.
The distribution of the replacement is absolutely continuous with respect
to the standard marginal, so the product and its pushforward are too. -/
theorem shifted_ac (i : ℕ) : shifted i ≪ gamma := by
  let g : ℝ → ℝ := fun t => t + amplitude i
  have hg : Measurable g := by fun_prop
  have hac : std.map g ≪ std := by
    change (gaussianReal 0 1).map (fun t => t + amplitude i) ≪ gaussianReal 0 1
    rw [gaussianReal_map_add_const, zero_add]
    exact (gaussianReal_absolutelyContinuous _ one_ne_zero).trans
      (gaussianReal_absolutelyContinuous' _ one_ne_zero)
  have hprod : gamma.prod (std.map g) ≪ gamma.prod std :=
    (Measure.AbsolutelyContinuous.rfl : gamma ≪ gamma).prod hac
  have map_pair : (gamma.prod std).map (Prod.map id g) = gamma.prod (std.map g) := by
    simpa using (Measure.map_prod_map gamma std measurable_id hg).symm
  have hreplace : (overwrite i) ∘ (Prod.map id g) =
      (fun x : X => x + step i) ∘ overwrite i := by
    funext p j
    by_cases hj : j = i
    · subst j; simp [overwrite, step, g]
    · simp [overwrite, step, hj, Ne.symm hj]
  have hdist : (gamma.prod (std.map g)).map (overwrite i) = shifted i := by
    rw [← map_pair, Measure.map_map (overwrite_measurable i) (measurable_id.prodMap hg), hreplace,
      ← Measure.map_map (by fun_prop) (overwrite_measurable i), gaussian_resample, shifted]
  have comp := hprod.map (overwrite_measurable i)
  rwa [hdist, gaussian_resample i] at comp

theorem mixture_ac : positiveMixture ≪ gamma := by
  unfold positiveMixture
  apply Measure.AbsolutelyContinuous.add_left_iff.mpr
  exact ⟨Measure.AbsolutelyContinuous.rfl.smul_left _,
    (Measure.absolutelyContinuous_sum_left (fun i => (shifted_ac i).smul_left _)).smul_left _⟩

end OMA.S_mo_200488

end

section

open MeasureTheory ProbabilityTheory

namespace OMA.S_mo_200488

/-- A finite weighted sum of independent standard Gaussian coordinates has the
centered Gaussian law with variance equal to the sum of the squared weights. -/
theorem partial_law (ξ : H) (N : ℕ) :
    HasLaw (fun x : X ↦ ∑ n ∈ Finset.range N, x n * ξ.val n)
      (gaussianReal 0 (∑ n ∈ Finset.range N, Real.toNNReal ((ξ.val n) ^ 2))) gamma := by
  let f (n : ℕ) (x : X) := x n * ξ.val n
  let v (n : ℕ) := Real.toNNReal ((ξ.val n) ^ 2)
  have hf (n : ℕ) : Measurable (f n) := (measurable_pi_apply n).mul_const _
  have hi : iIndepFun f gamma := iIndepFun_infinitePi
    (P := fun _ : ℕ => gaussianReal 0 1) (X := fun n (r : ℝ) => r * ξ.val n)
    (fun n => measurable_id.mul_const _)
  have hl (n : ℕ) : HasLaw (f n) (gaussianReal 0 (v n)) gamma := by
    have he := (measurePreserving_eval_infinitePi (fun _ : ℕ => gaussianReal 0 1) n).hasLaw
    have hv : Real.toNNReal ((ξ.val n) ^ 2) = NNReal.mk ((ξ.val n) ^ 2) (sq_nonneg _) :=
      Subtype.ext (Real.coe_toNNReal _ (sq_nonneg _))
    simpa [v, hv, f, gamma] using gaussianReal_mul_const he (ξ.val n)
  have hpartial (k : ℕ) : HasLaw (∑ n ∈ Finset.range k, f n)
      (gaussianReal 0 (∑ n ∈ Finset.range k, v n)) gamma := by
    induction k with
    | zero =>
      have : IsProbabilityMeasure gamma := by unfold gamma; infer_instance
      simp only [Finset.range_zero, Finset.sum_empty, gaussianReal_zero_var]
      exact ⟨by fun_prop, by simp [Pi.zero_def, Measure.map_const]⟩
    | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      refine ⟨ih.aemeasurable.add (hl k).aemeasurable, ?_⟩
      simpa only [zero_add] using gaussianReal_add_gaussianReal_of_indepFun
        (hi.indepFun_finsetSum_of_notMem hf (Finset.notMem_range_self (n := k)))
        ih.map_eq (hl k).map_eq
  have hfun : (∑ n ∈ Finset.range N, f n) = fun x => ∑ n ∈ Finset.range N, x n * ξ.val n := by
    ext x
    simp [Finset.sum_apply, f]
  exact hfun ▸ hpartial N

end OMA.S_mo_200488

end

section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal

namespace OMA.S_mo_200488

private instance pairingProb : IsProbabilityMeasure gamma := by
  unfold gamma
  infer_instance

private noncomputable def termG (ξ : H) (i : ℕ) (x : X) : ℝ := x i * ξ.val i
private noncomputable def sumG (ξ : H) (N : ℕ) (x : X) : ℝ :=
  ∑ i ∈ Finset.range N, termG ξ i x
private noncomputable def varG (ξ : H) (N : ℕ) : ℝ≥0 :=
  ∑ i ∈ Finset.range N, Real.toNNReal ((ξ.val i)^2)

private theorem varG_real (ξ : H) (N : ℕ) :
    (varG ξ N : ℝ) = ∑ i ∈ Finset.range N, (ξ.val i)^2 := by
  simp [varG, Real.coe_toNNReal', max_eq_left (sq_nonneg _)]

private theorem termG_sm (ξ : H) (i : ℕ) : StronglyMeasurable (termG ξ i) := by
  unfold termG
  fun_prop

private theorem sumG_sm (ξ : H) (n : ℕ) : StronglyMeasurable (sumG ξ n) := by
  unfold sumG termG
  fun_prop

theorem measurable_character (ξ : H) : Measurable (character ξ) := by
  have hh : StronglyMeasurable (fun x ↦ pairing x ξ) :=
    StronglyMeasurable.limUnder (fun n ↦ sumG_sm ξ n)
  unfold character
  exact Complex.continuous_exp.measurable.comp
    (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hh.measurable))

private theorem partial_integrable (ξ : H) (N : ℕ)
    (law : HasLaw (sumG ξ N) (gaussianReal 0 (varG ξ N)) gamma) :
    MemLp (sumG ξ N) 2 gamma := by
  have h : MemLp id 2 (gamma.map (sumG ξ N)) := by
    rw [law.map_eq]
    exact memLp_id_gaussianReal' _ (by norm_num)
  exact h.comp_of_map law.aemeasurable

private theorem l1Bound (ξ : H) (N : ℕ)
    (law : HasLaw (sumG ξ N) (gaussianReal 0 (varG ξ N)) gamma) :
    eLpNorm (sumG ξ N) 1 gamma ≤ ((1 + Real.toNNReal (∑' n, (ξ.val n)^2) : ℝ≥0) : ℝ≥0∞) := by
  have hmem := partial_integrable ξ N law
  have hint := hmem.integrable (by norm_num)
  have hmean : ∫ x, sumG ξ N x ∂gamma = 0 := law.integral_eq.trans integral_id_gaussianReal
  have hsq : (∫ x, (sumG ξ N x)^2 ∂gamma) = varG ξ N := by
    simpa only [variance_eq_integral law.aemeasurable, hmean, sub_zero] using
      law.variance_eq.trans variance_id_gaussianReal
  have hbound : ∫ x, ‖sumG ξ N x‖ ∂gamma ≤ 1 + varG ξ N := by
    calc
      _ ≤ ∫ x, 1 + (sumG ξ N x)^2 ∂gamma := by
        apply integral_mono hint.norm ((integrable_const _).add hmem.integrable_sq)
        intro x
        change ‖sumG ξ N x‖ ≤ 1 + (sumG ξ N x)^2
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> nlinarith [sq_nonneg (sumG ξ N x + 1), sq_nonneg (sumG ξ N x - 1), sq_nonneg (sumG ξ N x)]
      _ = _ := by rw [integral_add (integrable_const _) hmem.integrable_sq, hsq]; simp
  rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm hint]
  have hsum : (varG ξ N : ℝ) ≤ ∑' i, (ξ.val i)^2 := by
    rw [varG_real]
    exact ξ.prop.sum_le_tsum _ (fun _ _ ↦ sq_nonneg _)
  apply le_trans (ENNReal.ofReal_le_ofReal (hbound.trans (add_le_add_right hsum 1)))
  simp [tsum_nonneg (fun n ↦ sq_nonneg (ξ.val n)), ENNReal.ofReal]

theorem partial_tendsto_of_law (ξ : H)
    (law : ∀ N, HasLaw (fun x : X ↦ ∑ i ∈ Finset.range N, x i * ξ.val i)
      (gaussianReal 0 (∑ i ∈ Finset.range N, Real.toNNReal ((ξ.val i)^2))) gamma) :
    ∀ᵐ x ∂gamma, Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range N, x i * ξ.val i)
      atTop (𝓝 (pairing x ξ)) := by
  let F := Filtration.natural (termG ξ) (termG_sm ξ)
  have hbase := Filtration.stronglyAdapted_natural (termG_sm ξ)
  have had : StronglyAdapted F (fun n ↦ sumG ξ (n+1)) := by
    intro n
    unfold sumG
    exact Finset.stronglyMeasurable_fun_sum _ fun i hi ↦
      hbase.stronglyMeasurable_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have indep : iIndepFun (termG ξ) gamma :=
    iIndepFun_infinitePi (X := fun i t ↦ t * ξ.val i) (fun _ ↦ by fun_prop)
  have hmean (N : ℕ) : (∫ x, sumG ξ N x ∂gamma) = 0 :=
    (law N).integral_eq.trans integral_id_gaussianReal
  have hint (N : ℕ) : Integrable (sumG ξ N) gamma :=
    (partial_integrable ξ N (law N)).integrable (by norm_num)
  have hterm (i : ℕ) : (∫ x, termG ξ i x ∂gamma) = 0 := by
    have heq : termG ξ i = sumG ξ (i+1) - sumG ξ i := by
      ext x
      simp [sumG, Finset.sum_range_succ]
    simp_rw [heq, Pi.sub_apply, integral_sub (hint _) (hint _), hmean, sub_zero]
  have hm : Martingale (fun n ↦ sumG ξ (n+1)) F gamma := by
    apply martingale_of_condExp_sub_eq_zero_nat had (fun _ ↦ hint _)
    intro i
    have heq : sumG ξ (i+1+1) - sumG ξ (i+1) = termG ξ (i+1) := by
      ext x
      simp [sumG, Finset.sum_range_succ _ (i+1)]
    rw [heq]
    change gamma[termG ξ (i+1) | (Filtration.natural (termG ξ) (termG_sm ξ)) i] =ᵐ[gamma]
      fun _ ↦ (0 : ℝ)
    simpa [hterm] using indep.condExp_natural_ae_eq_of_lt (termG_sm ξ) (Nat.lt_succ_self i)
  filter_upwards [hm.submartingale.exists_ae_tendsto_of_bdd
    (fun n ↦ l1Bound ξ (n+1) (law _))] with x hx
  obtain ⟨a, ha⟩ := hx
  apply tendsto_nhds_limUnder
  exact ⟨a, (tendsto_add_atTop_iff_nat 1).mp ha⟩

private noncomputable def cexpG (r : ℝ) : ℂ := Complex.exp (Complex.I * (r : ℂ))

private theorem cexpG_cont : Continuous cexpG := by unfold cexpG; fun_prop

private theorem char_finite (ξ : H) (N : ℕ)
    (law : HasLaw (sumG ξ N) (gaussianReal 0 (varG ξ N)) gamma) :
    (∫ x, cexpG (sumG ξ N x) ∂gamma) = (Real.exp (-(varG ξ N : ℝ) / 2) : ℂ) := by
  calc
    _ = ∫ r, cexpG r ∂gaussianReal 0 (varG ξ N) :=
      law.integral_comp cexpG_cont.aestronglyMeasurable
    _ = charFun (gaussianReal 0 (varG ξ N)) 1 := by
      simp [charFun_apply_real, cexpG, mul_comm]
    _ = _ := by simp [charFun_gaussianReal, Complex.ofReal_exp, neg_div]

theorem integral_char_of_law (ξ : H)
    (law : ∀ N, HasLaw (fun x : X ↦ ∑ i ∈ Finset.range N, x i * ξ.val i)
      (gaussianReal 0 (∑ i ∈ Finset.range N, Real.toNNReal ((ξ.val i)^2))) gamma) :
    (∫ x, character ξ x ∂gamma) = (Real.exp (-(∑' n, (ξ.val n)^2) / 2) : ℂ) := by
  have hd : Tendsto (fun n ↦ ∫ x, cexpG (sumG ξ n x) ∂gamma) atTop
      (𝓝 (∫ x, character ξ x ∂gamma)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    · exact fun n ↦ (cexpG_cont.measurable.comp (sumG_sm ξ n).measurable).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      exact ae_of_all _ fun x ↦ by simp [cexpG, Complex.norm_exp]
    · filter_upwards [partial_tendsto_of_law ξ law] with x hx
      exact (cexpG_cont.tendsto _).comp hx
  simp_rw [char_finite ξ _ (law _), varG_real] at hd
  apply tendsto_nhds_unique hd
  exact (Complex.continuous_ofReal.tendsto _).comp
    ((Real.continuous_exp.tendsto _).comp ((ξ.prop.hasSum.tendsto_sum_nat.neg).div_const 2))

end OMA.S_mo_200488

end

section

namespace OMA.S_mo_200488

open MeasureTheory Filter
open scoped Topology

theorem partial_tendsto_pairing (ξ : H) :
    ∀ᵐ x ∂gamma, Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range N, x i * ξ.val i)
      atTop (𝓝 (pairing x ξ)) :=
  partial_tendsto_of_law ξ (partial_law ξ)

theorem integral_character (ξ : H) :
    (∫ x, character ξ x ∂gamma) = (Real.exp (-(∑' n, (ξ.val n)^2) / 2) : ℂ) :=
  integral_char_of_law ξ (partial_law ξ)

end OMA.S_mo_200488

end

section

namespace OMA.S_mo_200488

open Filter Finset
open scoped BigOperators Topology

noncomputable def fourierWeight (i : ℕ) : ℝ := (1 / 2 : ℝ) ^ (i + 1)

noncomputable def phase (a : ℕ → ℝ) (i : ℕ) : ℝ :=
  8 * Real.sqrt ((i : ℝ) + 1) * a i

noncomputable def phaseTerm (a : ℕ → ℝ) (i : ℕ) : ℂ :=
  (fourierWeight i : ℂ) * Complex.exp ((phase a i : ℂ) * Complex.I)

lemma fourierWeight_pos (i : ℕ) : 0 < fourierWeight i := by
  unfold fourierWeight
  positivity

lemma fourierWeight_hasSum : HasSum fourierWeight 1 := by
  have hfun : fourierWeight = fun i : ℕ ↦ (1 / 2 : ℝ)^i * (1/2) :=
    funext fun i ↦ pow_succ _ i
  have h := hasSum_geometric_two.mul_right (1 / 2)
  rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num] at h
  exact hfun.symm ▸ h

lemma summable_phaseTerm (a : ℕ → ℝ) : Summable (phaseTerm a) := by
  apply fourierWeight_hasSum.summable.of_norm_bounded
  intro i
  simp [phaseTerm, Complex.norm_exp_ofReal_mul_I, abs_of_pos (fourierWeight_pos i)]

/-- A single harmonic cutoff works for every frequency in the ball. -/
lemma exists_small_phase_below (c : ℝ) : ∃ N : ℕ, ∀ (a : ℕ → ℝ),
    Summable (fun i ↦ (a i)^2) → (∑' i, (a i)^2) ≤ c^2 →
    ∃ i < N, |phase a i| ≤ 1 := by
  obtain ⟨N, hN⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually
    (eventually_gt_atTop (64 * c^2))).exists
  refine ⟨N, fun a ha hc ↦ ?_⟩
  by_contra! hbad
  have hterm (i : ℕ) (hi : i ∈ range N) :
      1 / ((i : ℝ) + 1) ≤ 64 * (a i)^2 := by
    have hp := hbad i (mem_range.mp hi)
    have hsq : 1 ≤ (phase a i)^2 := by nlinarith [sq_abs (phase a i)]
    unfold phase at hsq
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at hsq
    apply (div_le_iff₀ (by positivity : 0 < (i : ℝ) + 1)).mpr
    nlinarith only [hsq]
  have htotal := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum] at htotal
  have hpart := ha.sum_le_tsum (range N) (fun i _ ↦ sq_nonneg (a i))
  change 64 * c^2 < ∑ i ∈ range N, 1 / ((i : ℝ) + 1) at hN
  linarith

lemma fourierWeight_le_transform (a : ℕ → ℝ) (j : ℕ) (hj : |phase a j| ≤ 1) :
    fourierWeight j ≤ ‖1 + ∑' i, phaseTerm a i‖ := by
  have hsum := summable_phaseTerm a
  have hr := Complex.hasSum_re hsum.hasSum
  have hwr := fourierWeight_hasSum.add hr
  let w := fun i ↦ fourierWeight i + (phaseTerm a i).re
  have hw (i : ℕ) : w i = fourierWeight i * (1 + Real.cos (phase a i)) := by
    simp [w, phaseTerm, Complex.exp_ofReal_mul_I_re, mul_add]
  have hw0 (i : ℕ) : 0 ≤ w i := by
    rw [hw]
    exact mul_nonneg (fourierWeight_pos i).le (by linarith [Real.neg_one_le_cos (phase a i)])
  have hc : 0 ≤ Real.cos (phase a j) := by
    apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le <;>
      linarith [(abs_le.mp hj).1, (abs_le.mp hj).2, Real.two_le_pi]
  calc
    fourierWeight j ≤ w j := by
      rw [hw]
      nlinarith [mul_nonneg (fourierWeight_pos j).le hc]
    _ ≤ ∑' i, w i := hwr.summable.le_tsum j (fun i _ ↦ hw0 i)
    _ = (1 + ∑' i, phaseTerm a i).re := by
      simpa [w] using hwr.tsum_eq
    _ ≤ _ := Complex.re_le_norm _

lemma fourier_ball_bound (c : ℝ) : ∃ δ : ℝ, 0 < δ ∧ ∀ a : ℕ → ℝ,
    Summable (fun i ↦ (a i)^2) → (∑' i, (a i)^2) ≤ c^2 →
    δ ≤ ‖(Real.exp (-(∑' i, (a i)^2) / 2) : ℂ) / 2 * (1 + ∑' i, phaseTerm a i)‖ := by
  obtain ⟨N, hN⟩ := exists_small_phase_below c
  refine ⟨Real.exp (-c^2 / 2) / 2 * fourierWeight N, by positivity [fourierWeight_pos N],
    fun a ha hc ↦ ?_⟩
  obtain ⟨j, hj, hja⟩ := hN a ha hc
  have hw : fourierWeight N ≤ fourierWeight j := by
    unfold fourierWeight
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  simp only [Complex.norm_two]
  apply mul_le_mul _ (hw.trans (fourierWeight_le_transform a j hja))
    (fourierWeight_pos N).le (by positivity)
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact Real.exp_le_exp.mpr (by linarith)

end OMA.S_mo_200488

end

section

namespace OMA.S_mo_200488

open MeasureTheory Filter
open scoped Topology ENNReal

lemma fourier_of_positive_measure (μ : Measure X) [IsFiniteMeasure μ] (ξ : H) :
    fourier μ.toSignedMeasure ξ = ∫ x, character ξ x ∂μ := by
  let j : JordanDecomposition X := ⟨μ, 0, Measure.MutuallySingular.zero_right⟩
  have he : μ.toSignedMeasure = j.toSignedMeasure := by
    simp [j, JordanDecomposition.toSignedMeasure]
  rw [fourier, SignedMeasure.toJordanDecomposition_eq he]
  simp [j]

private lemma finite_shift_partial (x : X) (ξ : H) (i N : ℕ) (hi : i < N) :
    ∑ j ∈ Finset.range N, (x + step i) j * ξ.val j =
      (∑ j ∈ Finset.range N, x j * ξ.val j) + phase ξ.val i := by
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)]
  · simp [step, amplitude, phase]
  · intro j _ hji
    simp [step, Ne.symm hji]

lemma integral_character_shift_of_partial (ξ : H)
    (hm : Measurable (character ξ))
    (hconv : ∀ᵐ x ∂gamma, Tendsto (fun N : ℕ ↦
      ∑ n ∈ Finset.range N, x n * ξ.val n) atTop (𝓝 (pairing x ξ))) (i : ℕ) :
    (∫ x, character ξ x ∂shifted i) =
      (∫ x, character ξ x ∂gamma) * Complex.exp ((phase ξ.val i : ℂ) * Complex.I) := by
  rw [shifted, integral_map (by fun_prop) hm.aestronglyMeasurable, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [hconv] with x hx
  have hadd : pairing (x + step i) ξ = pairing x ξ + phase ξ.val i := by
    apply Filter.Tendsto.limUnder_eq
    apply (hx.add_const (phase ξ.val i)).congr'
    filter_upwards [eventually_gt_atTop i] with N hN
    exact (finite_shift_partial x ξ i N hN).symm
  simp [character, hadd, mul_add, Complex.exp_add, mul_comm Complex.I (phase ξ.val i : ℂ)]

private lemma character_integrable {μ : Measure X} [IsFiniteMeasure μ] (ξ : H)
    (hm : Measurable (character ξ)) : Integrable (character ξ) μ := by
  apply (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
  exact .of_forall fun x ↦ (Complex.norm_exp_I_mul_ofReal (pairing x ξ)).le

lemma mixture_fourier_formula_of_gaussian (ξ : H) (hm : Measurable (character ξ))
    (hconv : ∀ᵐ x ∂gamma, Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
      x n * ξ.val n) atTop (𝓝 (pairing x ξ)))
    (hgauss : (∫ x, character ξ x ∂gamma) = (Real.exp (-(∑' i, (ξ.val i)^2) / 2) : ℂ)) :
    fourier positiveMixture.toSignedMeasure ξ =
      (Real.exp (-(∑' i, (ξ.val i)^2) / 2) : ℂ) / 2 * (1 + ∑' i, phaseTerm ξ.val i) := by
  let P := Measure.sum (fun i ↦ weight i • shifted i)
  have : IsProbabilityMeasure P := ⟨by
    simp [P, Measure.sum_apply, tsum_weight]⟩
  have hG := character_integrable (μ := gamma) ξ hm
  have hP := character_integrable (μ := P) ξ hm
  have hw (i : ℕ) : (weight i).toReal = fourierWeight i := by
    simp [weight, fourierWeight, one_div]
  let G : ℂ := Real.exp (-(∑' i, (ξ.val i)^2) / 2)
  have hterm (i : ℕ) : (∫ x, character ξ x ∂(weight i • shifted i)) =
      G * phaseTerm ξ.val i := by
    rw [integral_smul_measure, hw, integral_character_shift_of_partial ξ hm hconv, hgauss]
    simp only [Complex.real_smul, phaseTerm, G]
    ring
  have hsum : (∫ x, character ξ x ∂P) = G * ∑' i, phaseTerm ξ.val i := by
    rw [integral_sum_measure hP, ← tsum_mul_left]
    exact tsum_congr hterm
  rw [fourier_of_positive_measure, positiveMixture, integral_add_measure
    (hG.smul_measure (by simp)) (hP.smul_measure (by simp)), integral_smul_measure,
    integral_smul_measure, hgauss, hsum]
  simp [ENNReal.toReal_inv, Complex.real_smul, G]
  ring

lemma mixture_uniform_of_formula (h : ∀ ξ : H, fourier positiveMixture.toSignedMeasure ξ =
      (Real.exp (-(∑' i, (ξ.val i)^2) / 2) : ℂ) / 2 * (1 + ∑' i, phaseTerm ξ.val i)) :
    UniformNonvanishing positiveMixture.toSignedMeasure := by
  intro c hc
  obtain ⟨δ, hδ, hbound⟩ := fourier_ball_bound c
  refine ⟨δ, hδ, fun ξ hξ ↦ ?_⟩
  rw [h ξ]
  apply hbound _ ξ.property
  exact (Real.sqrt_le_iff.mp hξ).2

end OMA.S_mo_200488

end

section

namespace MO200488

open MeasureTheory ProbabilityTheory

/-- Chernoff's bound on both tails of a standard Gaussian, with a geometric
majorant for the coordinate thresholds. -/
theorem gaussian_abs_tail (i : ℕ) :
    (gaussianReal 0 1).real {t : ℝ | 4 * Real.sqrt ((i : ℝ) + 1) ≤ |t|} ≤
      2 * (1/128 : ℝ) ^ (i+1) := by
  let a := 4 * Real.sqrt ((i : ℝ) + 1)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have upper := measure_ge_le_exp_mul_mgf (μ := gaussianReal 0 1) (X := fun t : ℝ ↦ t)
    a ha (integrable_exp_mul_gaussianReal a)
  have lower := measure_le_le_exp_mul_mgf (μ := gaussianReal 0 1) (X := fun t : ℝ ↦ t)
    (-a) (neg_nonpos.mpr ha) (integrable_exp_mul_gaussianReal (-a))
  rw [mgf_fun_id_gaussianReal, ← Real.exp_add] at upper lower
  have hs := Real.sq_sqrt (by positivity : 0 ≤ (i : ℝ) + 1)
  have hmajor : Real.exp (-8) ≤ 1 / 128 := by
    have h1 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have h8 : 128 ≤ Real.exp 8 := by
      have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h1 8
      rw [← Real.exp_nat_mul] at hp
      norm_num at hp
      linarith
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h8
  have hnorm : -a * a + (0 * a + (↑(1 : NNReal) : ℝ) * a ^ 2 / 2) =
      ((i+1 : ℕ) : ℝ) * (-8) := by
    dsimp [a]
    push_cast
    nlinarith
  have hnorm' : -(-a) * (-a) + (0 * (-a) + (↑(1 : NNReal) : ℝ) * (-a) ^ 2 / 2) =
      ((i+1 : ℕ) : ℝ) * (-8) := by simpa using hnorm
  rw [hnorm, Real.exp_nat_mul] at upper
  rw [hnorm', Real.exp_nat_mul] at lower
  have hu : {t : ℝ | a ≤ |t|} = {t : ℝ | a ≤ t} ∪ {t : ℝ | t ≤ -a} := by
    ext t
    change a ≤ |t| ↔ a ≤ t ∨ t ≤ -a
    rw [abs_eq_max_neg, le_max_iff]
    exact or_congr_right (by constructor <;> intro h <;> linarith)
  change (gaussianReal 0 1).real {t : ℝ | a ≤ |t|} ≤ _
  rw [hu]
  have hab := measureReal_union_le (μ := gaussianReal 0 1) {t : ℝ | a ≤ t} {t : ℝ | t ≤ -a}
  have hp := pow_le_pow_left₀ (Real.exp_pos _).le hmajor (i+1)
  linarith

end MO200488

end

section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MO200488

private theorem gaussian_box_of_marginals
    (htail : ∀ i : ℕ, (gaussianReal 0 1).real {t : ℝ | 4 * Real.sqrt ((i : ℝ) + 1) ≤ |t|} ≤
      2 * (1 / 128 : ℝ) ^ (i + 1)) :
    125 / 127 ≤ (Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)).real
      {x : ℕ → ℝ | ∀ i, |x i| < 8 * Real.sqrt ((i : ℝ) + 1) / 2} := by
  let γ := Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)
  let tail (i : ℕ) := {t : ℝ | 4 * Real.sqrt ((i : ℝ) + 1) ≤ |t|}
  let bad (i : ℕ) := (Function.eval i : (ℕ → ℝ) → ℝ) ⁻¹' tail i
  have ht (i : ℕ) : MeasurableSet (tail i) :=
    measurableSet_le measurable_const measurable_id.abs
  have hb (i : ℕ) : MeasurableSet (bad i) := (measurable_pi_apply i) (ht i)
  have hm (i : ℕ) : γ (bad i) ≤ ENNReal.ofReal (2 * (1 / 128 : ℝ) ^ (i + 1)) := by
    have he := (measurePreserving_eval_infinitePi (fun _ : ℕ => gaussianReal 0 1) i).measure_preimage
      (ht i).nullMeasurableSet
    change γ ((Function.eval i) ⁻¹' tail i) ≤ _
    rw [show γ ((Function.eval i) ⁻¹' tail i) = (gaussianReal 0 1) (tail i) from he,
      ← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (htail i)
  have hsum : HasSum (fun i : ℕ => 2 * (1 / 128 : ℝ) ^ (i + 1)) (2 / 127 : ℝ) := by
    have h := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 128)
      (by norm_num : (1 / 128 : ℝ) < 1)).mul_left (2 * (1 / 128 : ℝ))
    rw [show (2 / 127 : ℝ) = 2 * (1 / 128 : ℝ) * (1 - 1 / 128)⁻¹ by norm_num]
    simpa only [pow_succ', ← mul_assoc] using h
  have hu : γ (⋃ i, bad i) ≤ ENNReal.ofReal (2 / 127) := calc
    _ ≤ ∑' i, γ (bad i) := measure_iUnion_le _
    _ ≤ ∑' i : ℕ, ENNReal.ofReal (2 * (1 / 128 : ℝ) ^ (i + 1)) := ENNReal.tsum_le_tsum hm
    _ = _ := by rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum.summable, hsum.tsum_eq]
  have hreal : γ.real (⋃ i, bad i) ≤ 2 / 127 := by
    simpa only [measureReal_def, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2 / 127)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hu
  have event : {x : ℕ → ℝ | ∀ i, |x i| < 8 * Real.sqrt ((i : ℝ) + 1) / 2} = (⋃ i, bad i)ᶜ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, not_exists, bad, tail,
      Set.mem_preimage, not_le, show ∀ t : ℝ, 8 * t / 2 = 4 * t from fun t => by ring]
  change 125 / 127 ≤ γ.real _
  rw [event, measureReal_compl (MeasurableSet.iUnion hb), probReal_univ]
  linarith

/-- The probability that every coordinate lies in its central interval is at least 125/127. -/
theorem gaussian_box_lower_bound :
    (125 / 127 : ℝ) ≤ (Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)).real
      {x : ℕ → ℝ | ∀ i, |x i| < 8 * Real.sqrt ((i : ℝ) + 1) / 2} :=
  gaussian_box_of_marginals gaussian_abs_tail

theorem gaussian_box_real_gt_half :
    (1 / 2 : ℝ) < (Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)).real
      {x : ℕ → ℝ | ∀ i, |x i| < 8 * Real.sqrt ((i : ℝ) + 1) / 2} :=
  lt_of_lt_of_le (by norm_num) gaussian_box_lower_bound

theorem gaussian_box_gt_half :
    (1 / 2 : ℝ≥0∞) < (Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1))
      {x : ℕ → ℝ | ∀ i, |x i| < 8 * Real.sqrt ((i : ℝ) + 1) / 2} := by
  apply (ENNReal.toReal_lt_toReal (by finiteness) (measure_ne_top _ _)).mp
  simpa [measureReal_def] using gaussian_box_real_gt_half

end MO200488

end

section

namespace OMA.S_mo_200488.Parity

open MeasureTheory Set
open scoped ENNReal

abbrev Space := ℕ → ℝ

noncomputable def partialSum (a : ℕ → ℝ) (n : ℕ) (x : Space) : ℤ :=
  ∑ i ∈ Finset.range n, ⌊x i / a i + 1/2⌋

/-- The integer sum represents the exponent in the partial product of signs. -/
def event (a : ℕ → ℝ) (b : ℤ) : Set Space :=
  {x | ∃ N : ℕ, ∀ n ≥ N, partialSum a n x % 2 = b}

theorem measurable_event (a : ℕ → ℝ) (b : ℤ) : MeasurableSet (event a b) := by
  have hm (n : ℕ) : Measurable (partialSum a n) := by
    unfold partialSum
    fun_prop
  have hmod (n) : Measurable (fun x ↦ partialSum a n x % 2) :=
    (Measurable.of_discrete : Measurable (fun z : ℤ ↦ z % 2)).comp (hm n)
  have eqset : event a b = ⋃ N : ℕ, ⋂ n : ℕ, {x | partialSum a (N+n) x % 2 = b} := by
    ext x
    simp only [event, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
    constructor
    · rintro ⟨N,hN⟩
      exact ⟨N, fun n ↦ hN _ (by omega)⟩
    · rintro ⟨N,hN⟩
      refine ⟨N, fun n hn ↦ ?_⟩
      simpa [Nat.add_sub_of_le hn] using hN (n-N)
  rw [eqset]
  exact MeasurableSet.iUnion (fun N ↦ MeasurableSet.iInter
    (fun n ↦ (hmod (N+n)) (measurableSet_singleton b)))

theorem disjoint_events (a : ℕ → ℝ) : Disjoint (event a 0) (event a 1) := by
  apply Set.disjoint_left.mpr
  intro x ⟨N,hN⟩ ⟨M,hM⟩
  have h := hN (max N M) (le_max_left ..)
  have h' := hM (max N M) (le_max_right ..)
  omega

theorem box_subset (a : ℕ → ℝ) (ha : ∀ i, 0 < a i) :
    {x : Space | ∀ i, |x i| < a i / 2} ⊆ event a 0 := by
  intro x hx
  have hzero (i) : ⌊x i / a i + 1/2⌋ = 0 := by
    apply Int.floor_eq_iff.mpr
    obtain ⟨hl,hu⟩ := abs_lt.mp (hx i)
    have h1 : -(1/2:ℝ) < x i / a i := (lt_div_iff₀ (ha i)).mpr (by linarith)
    have h2 : x i / a i < (1/2:ℝ) := (div_lt_iff₀ (ha i)).mpr (by linarith)
    norm_num
    constructor <;> linarith
  exact ⟨0,fun n _ ↦ by simp only [partialSum,hzero,Finset.sum_const_zero,Int.zero_emod]⟩

/-- Adding the one-coordinate step increases every subsequent partial sum by one. -/
theorem partial_step (a : ℕ → ℝ) (ha : ∀ i, 0 < a i) (step : ℕ → Space)
    (hs : ∀ i j, step i j = if i=j then a i else 0)
    (x : Space) (i n : ℕ) (hi : i < n) :
    partialSum a n (x + step i) = partialSum a n x + 1 := by
  have term (j : ℕ) : ⌊(x + step i) j / a j + 1/2⌋ =
      ⌊x j / a j + 1/2⌋ + (if i=j then (1:ℤ) else 0) := by
    by_cases h : i=j
    · subst j
      simp only [Pi.add_apply, hs, ↓reduceIte, add_div, div_self (ha _).ne']
      rw [show x i / a i + 1 + 1/2 = (x i/a i+1/2)+1 by ring, Int.floor_add_one]
    · simp [Pi.add_apply,hs,h]
  simp only [partialSum, term, Finset.sum_add_distrib]
  simp [Finset.mem_range.mpr hi]

theorem mem_step_iff (a : ℕ → ℝ) (ha : ∀ i, 0 < a i) (step : ℕ → Space)
    (hs : ∀ i j, step i j = if i=j then a i else 0)
    (x : Space) (i : ℕ) (b : ℤ) (hb : b=0 ∨ b=1) :
    x + step i ∈ event a b ↔ x ∈ event a (1-b) := by
  constructor <;> rintro ⟨N,hN⟩ <;> refine ⟨max N (i+1),fun n hn ↦ ?_⟩
  · have h := hN n (by omega)
    rw [partial_step a ha step hs x i n (by omega)] at h
    rcases hb with rfl | rfl <;> omega
  · rw [partial_step a ha step hs x i n (by omega)]
    have h := hN n (by omega)
    rcases hb with rfl | rfl <;> omega

/-- Evaluation on a translated parity event for the weighted sum of coordinate translates. -/
theorem weighted_swap (γ : Measure Space) (a : ℕ → ℝ) (ha : ∀ i, 0 < a i)
    (step : ℕ → Space) (hs : ∀ i j, step i j = if i=j then a i else 0)
    (w : ℕ → ℝ≥0∞) (hw : ∑' i, w i = 1) (h : Space) (b : ℤ) (hb : b=0 ∨ b=1) :
    (Measure.sum (fun i ↦ w i • (γ.map (fun x : Space ↦ x + step i))))
      ((fun x : Space ↦ x + h) ⁻¹' event a b) =
    γ ((fun x : Space ↦ x + h) ⁻¹' event a (1-b)) := by
  let E (k : ℤ) := (fun x : Space ↦ x + h) ⁻¹' event a k
  have hE (k) : MeasurableSet (E k) := (measurable_event a k).preimage (measurable_id.add_const h)
  have flip (i) : (fun x : Space ↦ x + step i) ⁻¹' E b = E (1-b) := by
    ext x
    change x + step i + h ∈ event a b ↔ x + h ∈ event a (1-b)
    rw [add_right_comm]
    exact mem_step_iff a ha step hs (x+h) i b hb
  have mapval (i) : γ.map (fun x : Space ↦ x + step i) (E b) = γ (E (1-b)) := by
    rw [Measure.map_apply (show Measurable (fun x : Space ↦ x + step i) by fun_prop) (hE b), flip]
  change (Measure.sum _) (E b) = γ (E (1-b))
  rw [Measure.sum_apply _ (hE b)]
  simp only [Measure.smul_apply, smul_eq_mul]
  simp only [mapval]
  rw [ENNReal.tsum_mul_right, hw, one_mul]

/-- The centered box makes evaluation of the parity difference positive on the Gaussian. -/
theorem measure_gap (γ : Measure Space) [IsProbabilityMeasure γ] (a : ℕ → ℝ) (ha : ∀ i, 0 < a i)
    (hbox : 1/2 < γ.real {x : Space | ∀ i, |x i| < a i / 2}) :
    γ.real (event a 1) < γ.real (event a 0) := by
  have hp := measureReal_mono (μ := γ) (box_subset a ha)
  have hu := measureReal_mono (μ := γ) (Set.subset_univ (event a 0 ∪ event a 1))
  rw [measureReal_union (disjoint_events a) (measurable_event a 1), probReal_univ] at hu
  linarith

/-- Evaluation on the two disjoint events has norm at most one for total variation. -/
theorem difference_le_variation {Y : Type*} [MeasurableSpace Y]
    (ν : SignedMeasure Y) (P M : Set Y) (hM : MeasurableSet M) (hd : Disjoint P M) :
    ν P - ν M ≤ ν.totalVariation.real Set.univ := by
  have hp := ν.norm_le_totalVariation P
  have hm := ν.norm_le_totalVariation M
  have hu := measureReal_mono (μ := ν.totalVariation) (Set.subset_univ (P ∪ M))
  rw [measureReal_union hd hM] at hu
  rw [Real.norm_eq_abs] at hp hm
  linarith [le_abs_self (ν P), neg_le_abs (ν M)]

end OMA.S_mo_200488.Parity

end

section

namespace OMA.S_mo_200488.Parity

open MeasureTheory Set
open scoped ENNReal

/-- If the translated measures have equal evaluations on two disjoint events,
their entire span has total-variation distance at least the Gaussian evaluation gap. -/
theorem span_separation (μ : SignedMeasure X) (P M : Set X)
    (hP : MeasurableSet P) (hM : MeasurableSet M) (hd : Disjoint P M)
    (balanced : ∀ h : H, translate h μ P = translate h μ M)
    [IsProbabilityMeasure gamma] (ρ : SignedMeasure X) (hρ : ρ ∈ shiftedSpan μ) :
    gamma.real P - gamma.real M ≤ tv (gamma.toSignedMeasure - ρ) := by
  let equalEvents : Submodule ℝ (SignedMeasure X) := {
    carrier := {σ | σ P = σ M}
    zero_mem' := rfl
    add_mem' := by intro σ τ hσ hτ; change σ P + τ P = σ M + τ M; rw [hσ,hτ]
    smul_mem' := by intro r σ hσ; change r * σ P = r * σ M; rw [hσ] }
  have hspan : shiftedSpan μ ≤ equalEvents := by
    apply Submodule.span_le.mpr
    rintro _ ⟨h,rfl⟩
    exact balanced h
  have hbal : ρ P = ρ M := hspan hρ
  have bound := difference_le_variation (gamma.toSignedMeasure - ρ) P M hM hd
  change (gamma.toSignedMeasure P - ρ P) - (gamma.toSignedMeasure M - ρ M) ≤ _ at bound
  rw [Measure.toSignedMeasure_apply_measurable hP, Measure.toSignedMeasure_apply_measurable hM,
      hbal] at bound
  unfold tv
  linarith

theorem not_dense_of_balanced (μ : SignedMeasure X) (P M : Set X)
    (hP : MeasurableSet P) (hM : MeasurableSet M) (hd : Disjoint P M)
    (balanced : ∀ h : H, translate h μ P = translate h μ M)
    [IsProbabilityMeasure gamma] (gap : gamma.real M < gamma.real P) : ¬DenseShifts μ := by
  intro dense
  have hac : gamma.toSignedMeasure.totalVariation ≪ gamma := by
    rw [SignedMeasure.totalVariation_eq_variation, Measure.variation_toSignedMeasure]
  obtain ⟨ρ,hρ,hlt⟩ := dense gamma.toSignedMeasure hac (gamma.real P - gamma.real M)
    (sub_pos.mpr gap)
  exact (not_lt_of_ge (span_separation μ P M hP hM hd balanced ρ hρ)) hlt

end OMA.S_mo_200488.Parity

end

section

namespace OMA.S_mo_200488

open MeasureTheory Set

/-- The mass on each eventual-parity event equals the mass on the other event,
even after an arbitrary Cameron–Martin translation of the mixture. -/
theorem mixture_translates_balanced (h : H) :
    translate h positiveMixture.toSignedMeasure (Parity.event amplitude 0) =
      translate h positiveMixture.toSignedMeasure (Parity.event amplitude 1) := by
  let E (b : ℤ) := (fun x : X ↦ x + h.val) ⁻¹' Parity.event amplitude b
  have hT : Measurable (fun x : X ↦ x + h.val) := by fun_prop
  have hE (b) : MeasurableSet (E b) := (Parity.measurable_event _ _).preimage hT
  have swap (b : ℤ) (hb : b=0 ∨ b=1) :
      (Measure.sum (fun i ↦ weight i • shifted i)) (E b) = gamma (E (1-b)) :=
    Parity.weighted_swap gamma amplitude amplitude_pos step (fun _ _ ↦ rfl)
      weight tsum_weight h.val b hb
  have heq : positiveMixture (E 0) = positiveMixture (E 1) := by
    simp only [positiveMixture, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      swap 0 (Or.inl rfl), swap 1 (Or.inr rfl), sub_zero, sub_self]
    exact add_comm _ _
  unfold translate
  rw [VectorMeasure.map_apply _ hT (Parity.measurable_event _ _),
      VectorMeasure.map_apply _ hT (Parity.measurable_event _ _),
      Measure.toSignedMeasure_apply_measurable (hE 0), Measure.toSignedMeasure_apply_measurable (hE 1)]
  exact congrArg ENNReal.toReal heq

/-- The product Gaussian witnesses failure of total-variation density. -/
theorem mixture_not_dense_of_box
    (hbox : 1/2 < gamma.real {x : X | ∀ i, |x i| < amplitude i / 2}) :
    ¬ DenseShifts positiveMixture.toSignedMeasure :=
  Parity.not_dense_of_balanced _ _ _ (Parity.measurable_event _ _) (Parity.measurable_event _ _)
    (Parity.disjoint_events _) mixture_translates_balanced
    (Parity.measure_gap gamma amplitude amplitude_pos hbox)

theorem mixture_not_dense : ¬ DenseShifts positiveMixture.toSignedMeasure :=
  mixture_not_dense_of_box MO200488.gaussian_box_real_gt_half

/-- The Gaussian is separated from the entire span by an explicit total-variation gap. -/
theorem mixture_span_distance (ρ : SignedMeasure X) (hρ : ρ ∈ shiftedSpan positiveMixture.toSignedMeasure) :
    (123/127 : ℝ) ≤ tv (gamma.toSignedMeasure - ρ) := by
  have hbox : (125/127 : ℝ) ≤ gamma.real {x : X | ∀ i, |x i| < amplitude i / 2} :=
    MO200488.gaussian_box_lower_bound
  have hp := measureReal_mono (μ := gamma) (Parity.box_subset amplitude amplitude_pos)
  have hu := measureReal_mono (μ := gamma)
    (Set.subset_univ (Parity.event amplitude 0 ∪ Parity.event amplitude 1))
  rw [measureReal_union (Parity.disjoint_events _) (Parity.measurable_event _ _), probReal_univ] at hu
  have hs := Parity.span_separation _ _ _ (Parity.measurable_event _ _) (Parity.measurable_event _ _)
    (Parity.disjoint_events _) mixture_translates_balanced ρ hρ
  linarith

end OMA.S_mo_200488

end

section

namespace OMA.S_mo_200488

open MeasureTheory

theorem mixture_fourier_formula (ξ : H) : fourier positiveMixture.toSignedMeasure ξ =
    (Real.exp (-(∑' i, (ξ.val i)^2) / 2) : ℂ) / 2 * (1 + ∑' i, phaseTerm ξ.val i) :=
  mixture_fourier_formula_of_gaussian ξ (measurable_character ξ)
    (partial_tendsto_pairing ξ) (integral_character ξ)

theorem mixture_uniform_nonvanishing : UniformNonvanishing positiveMixture.toSignedMeasure :=
  mixture_uniform_of_formula mixture_fourier_formula

end OMA.S_mo_200488

end

section

namespace OMA.S_mo_200488

open MeasureTheory

theorem disprove_with_mixture (uniform : UniformNonvanishing positiveMixture.toSignedMeasure) :
    ¬ (type_of% @OMA.S_mo_200488.main) := by
  intro statement
  have dominated : positiveMixture.toSignedMeasure.totalVariation ≪ gamma := by
    rw [SignedMeasure.totalVariation_eq_variation, Measure.variation_toSignedMeasure]
    exact mixture_ac
  exact mixture_not_dense ((statement positiveMixture.toSignedMeasure dominated).mpr uniform)

end OMA.S_mo_200488

end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_200488.main) :=
  OMA.S_mo_200488.disprove_with_mixture OMA.S_mo_200488.mixture_uniform_nonvanishing
