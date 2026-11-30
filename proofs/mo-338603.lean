import OMAStatements.S_mo_338603
import Mathlib

section
/-!
# Finite quadrant counts for the critical Hamming radius

For a quarter-turn invariant pair of integer-valued statistics, the four
open quadrants have equal mass after the axes are removed. The second
lemma bounds the effect of perturbing either statistic. All counts are
unnormalized, so the conclusions also apply to uniform probabilities.
-/

namespace OMA.S_mo_338603.Critical

open Finset

/-- Number of outcomes satisfying an event on a finite uniform sample. -/
noncomputable def count {Ω : Type*} [Fintype Ω] (p : Ω → Prop) : ℕ := by
  classical
  exact ∑ w, if p w then 1 else 0

theorem count_eq_filter_card {Ω : Type*} [Fintype Ω] (p : Ω → Prop) [DecidablePred p] :
    count p = (univ.filter p).card := by
  calc
    _ = ∑ w, if p w then (1 : ℕ) else 0 := by
      unfold count
      apply sum_congr rfl
      intro w _
      by_cases h : p w <;> simp [h]
    _ = _ := sum_boole p univ

private theorem count_invariant {Ω : Type*} [Fintype Ω] (e : Ω ≃ Ω)
    (p q : Ω → Prop) (h : ∀ w, p (e w) ↔ q w) : count p = count q := by
  classical
  unfold count
  rw [← e.sum_comp (fun w ↦ if p w then (1 : ℕ) else 0)]
  simp_rw [h]

/-- Four times the open negative quadrant count is the number of outcomes
off the axes, for any finite pair whose distribution is quarter-turn invariant. -/
theorem four_quadrants {Ω : Type*} [Fintype Ω] (e : Ω ≃ Ω) (s t : Ω → ℤ)
    (hs : ∀ w, s (e w) = t w) (ht : ∀ w, t (e w) = -s w) :
    4 * count (fun w ↦ s w < 0 ∧ t w < 0) +
      count (fun w ↦ s w = 0 ∨ t w = 0) = Fintype.card Ω := by
  classical
  let q₀ := fun w ↦ s w < 0 ∧ t w < 0
  let q₁ := fun w ↦ 0 < s w ∧ t w < 0
  let q₂ := fun w ↦ 0 < s w ∧ 0 < t w
  let q₃ := fun w ↦ s w < 0 ∧ 0 < t w
  let axis := fun w ↦ s w = 0 ∨ t w = 0
  have h₁ : count q₀ = count q₁ := count_invariant e q₀ q₁ (by
    intro w; simp only [q₀, q₁, hs, ht]; omega)
  have h₂ : count q₁ = count q₂ := count_invariant e q₁ q₂ (by
    intro w; simp only [q₁, q₂, hs, ht]; omega)
  have h₃ : count q₂ = count q₃ := count_invariant e q₂ q₃ (by
    intro w; simp only [q₂, q₃, hs, ht]; omega)
  have htotal : count q₀ + count q₁ + count q₂ + count q₃ + count axis = Fintype.card Ω := by
    unfold count
    simp only [← sum_add_distrib]
    calc
      _ = ∑ _ : Ω, 1 := by
        apply sum_congr rfl
        intro w _
        dsimp [q₀, q₁, q₂, q₃, axis]
        split_ifs <;> omega
      _ = _ := by simp
  change 4 * count q₀ + count axis = _
  omega

/-- On pairs of equal finite blocks, swapping the blocks while reflecting
one realizes the quarter-turn used in the overlap estimate. -/
theorem equal_block_quadrants {Ω : Type*} [Fintype Ω] (e : Ω ≃ Ω) (a : Ω → ℤ)
    (he : ∀ w, a (e w) = -a w) :
    4 * count (fun w : Ω × Ω ↦ a w.1 + a w.2 < 0 ∧ a w.1 - a w.2 < 0) +
      count (fun w : Ω × Ω ↦ a w.1 + a w.2 = 0 ∨ a w.1 - a w.2 = 0) =
        Fintype.card (Ω × Ω) := by
  let turn := (Equiv.prodComm Ω Ω).trans (Equiv.prodCongr e (Equiv.refl Ω))
  apply four_quadrants turn
  · intro w
    change a (e w.2) + a w.1 = _
    rw [he]
    omega
  · intro w
    change a (e w.2) - a w.1 = _
    rw [he]
    omega

/-- Off the two axis strips, perturbations of magnitude at most the
strip width preserve membership in the open negative quadrant. -/
private theorem sign_stable (s t u v L : ℤ)
    (hs : L < |s|) (ht : L < |t|) (hu : |u - s| ≤ L) (hv : |v - t| ≤ L) :
    (s < 0 ∧ t < 0) ↔ (u < 0 ∧ v < 0) := by
  rw [lt_abs] at hs ht
  rw [abs_le] at hu hv
  omega

/-- The error in the quadrant count is bounded by the sum of the two
axis strip counts and the count of large perturbations. -/
theorem perturbation_bound {Ω : Type*} [Fintype Ω] (s t u v : Ω → ℤ)
    (L : ℤ) :
    |(count (fun w ↦ u w < 0 ∧ v w < 0) : ℤ) -
      count (fun w ↦ s w < 0 ∧ t w < 0)| ≤
        (count (fun w ↦ |s w| ≤ L) : ℤ) + count (fun w ↦ |t w| ≤ L) +
        count (fun w ↦ L < |u w - s w| ∨ L < |v w - t w|) := by
  classical
  let p := fun w ↦ u w < 0 ∧ v w < 0
  let q := fun w ↦ s w < 0 ∧ t w < 0
  let b₁ := fun w ↦ |s w| ≤ L
  let b₂ := fun w ↦ |t w| ≤ L
  let b₃ := fun w ↦ L < |u w - s w| ∨ L < |v w - t w|
  have bound (P Q : Ω → Prop) (stable : ∀ w, ¬b₁ w → ¬b₂ w → ¬b₃ w → (P w → Q w)) :
      count P ≤ count Q + count b₁ + count b₂ + count b₃ := by
    unfold count
    simp only [← sum_add_distrib]
    apply sum_le_sum
    intro w _
    have H := stable w
    split_ifs <;> grind
  have same w (h₁ : ¬b₁ w) (h₂ : ¬b₂ w) (h₃ : ¬b₃ w) : q w ↔ p w := by
    apply sign_stable _ _ _ _ _
    · exact lt_of_not_ge h₁
    · exact lt_of_not_ge h₂
    · exact le_of_not_gt (fun h ↦ h₃ (Or.inl h))
    · exact le_of_not_gt (fun h ↦ h₃ (Or.inr h))
  have H₁ := bound p q fun w h₁ h₂ h₃ ↦ (same w h₁ h₂ h₃).mpr
  have H₂ := bound q p fun w h₁ h₂ h₃ ↦ (same w h₁ h₂ h₃).mp
  change |(count p : ℤ) - count q| ≤ (count b₁ : ℤ) + count b₂ + count b₃
  rw [abs_le]
  omega

/-- Splitting off a single bit separates a cube sum into two tail sums. -/
theorem sum_cube_succ {R : Type*} [AddCommMonoid R] (d : ℕ)
    (f : (Fin (d + 1) → Bool) → R) :
    ∑ z, f z = (∑ z, f (Fin.cons false z)) + ∑ z, f (Fin.cons true z) := by
  rw [← (Fin.consEquiv (fun _ : Fin (d + 1) ↦ Bool)).sum_comp f]
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  first | rfl | exact add_comm _ _

theorem count_cube_succ (d : ℕ) (p : (Fin (d + 1) → Bool) → Prop) :
    count p = count (fun z ↦ p (Fin.cons false z)) + count (fun z ↦ p (Fin.cons true z)) := by
  classical
  exact sum_cube_succ d (fun z ↦ if p z then (1 : ℕ) else 0)

theorem hammingDist_cons {d : ℕ} (a b : Bool) (x y : Fin d → Bool) :
    hammingDist (Fin.cons (α := fun _ : Fin (d + 1) ↦ Bool) a x)
      (Fin.cons (α := fun _ : Fin (d + 1) ↦ Bool) b y) =
        (if a = b then 0 else 1) + hammingDist x y := by
  simp [hammingDist, Fin.card_filter_univ_succ']

/-- The exact binomial shell law for the uniform Hamming cube. -/
theorem count_hamming_shell (d r : ℕ) (u : Fin d → Bool) :
    count (fun z ↦ hammingDist z u = r) = d.choose r := by
  classical
  induction d generalizing r with
  | zero =>
    have hd (z : Fin 0 → Bool) : hammingDist z u = 0 := by simp [hammingDist]
    cases r <;> simp [count, hd]
  | succ d ih =>
    cases r with
    | zero => simp [count]
    | succ r =>
      obtain ⟨a, y, rfl⟩ : ∃ (a : Bool) (y : Fin d → Bool), u = Fin.cons a y :=
        ⟨u 0, Fin.tail u, (Fin.cons_self_tail u).symm⟩
      rw [count_cube_succ]
      cases a <;> (
        simp only [hammingDist_cons, Bool.false_eq_true, Bool.true_eq_false, if_false,
          if_true, zero_add, Nat.one_add, Nat.succ.injEq]
        rw [ih, ih, Nat.choose_succ_succ]
        all_goals simp only [Nat.succ_eq_add_one, Nat.add_comm])

/-- A square-root bound on every atom, stated in integers to avoid division
and rounding. It implies that the largest probability in a fair binomial
distribution of size 2m is at most 1 / sqrt(m+1). -/
theorem binomial_atom_sq_bound (m r : ℕ) :
    (m + 1) * ((2 * m).choose r) ^ 2 ≤ 16 ^ m := by
  suffices h : (m + 1) * m.centralBinom ^ 2 ≤ 16 ^ m by
    exact le_trans (by gcongr; exact Nat.choose_le_centralBinom r m) h
  induction m with
  | zero => simp
  | succ m ih =>
    have hpol : (m + 2) * (2 * (2 * m + 1)) ^ 2 ≤ 16 * (m + 1) ^ 3 := by
      nlinarith
    have hfac := Nat.succ_mul_centralBinom_succ m
    have hcancel : 0 < (m + 1) ^ 2 := by positivity
    apply Nat.le_of_mul_le_mul_left _ hcancel
    calc
      _ = (m + 2) * ((m + 1) * (m + 1).centralBinom) ^ 2 := by ring
      _ = ((m + 2) * (2 * (2 * m + 1)) ^ 2) * m.centralBinom ^ 2 := by rw [hfac]; ring
      _ ≤ (16 * (m + 1) ^ 3) * m.centralBinom ^ 2 := Nat.mul_le_mul_right _ hpol
      _ = (m + 1) ^ 2 * (16 * ((m + 1) * m.centralBinom ^ 2)) := by ring
      _ ≤ (m + 1) ^ 2 * 16 ^ (m + 1) := by
        rw [pow_succ (16 : ℕ) m, mul_comm (16 ^ m) 16]
        gcongr

/-- An integer anti-concentration estimate for each Hamming sphere, with
the same normalization as the uniform cube sample. -/
theorem hamming_shell_sq_bound (m r : ℕ) (u : Fin (2 * m) → Bool) :
    (m + 1) * (count (fun z ↦ hammingDist z u = r)) ^ 2 ≤ 16 ^ m := by
  rw [count_hamming_shell]
  exact binomial_atom_sq_bound m r

/-- A band containing k possible distances has at most k times the central
shell count. This bound applies to arbitrary finite collections of radii. -/
theorem hamming_band_bound (m : ℕ) (u : Fin (2 * m) → Bool) (radii : Finset ℕ) :
    count (fun z ↦ hammingDist z u ∈ radii) ≤ radii.card * m.centralBinom := by
  classical
  calc
    _ = ∑ r ∈ radii, count (fun z ↦ hammingDist z u = r) := by
      simp only [count_eq_filter_card]
      exact (sum_card_fiberwise_eq_card_filter univ radii (fun z ↦ hammingDist z u)).symm
    _ ≤ ∑ _ ∈ radii, m.centralBinom := by
      apply sum_le_sum
      intro r _
      rw [count_hamming_shell]
      exact Nat.choose_le_centralBinom r m
    _ = _ := by simp

/-- Twice the centered Hamming distance is integer-valued in every dimension. -/
def imbalance {d : ℕ} (u z : Fin d → Bool) : ℤ :=
  2 * (hammingDist z u : ℤ) - d

/-- Complementing the sampled vertex reverses its imbalance about any fixed center. -/
theorem imbalance_flip {d : ℕ} (u z : Fin d → Bool) :
    imbalance u (fun i ↦ !(z i)) = -imbalance u z := by
  have hp (i : Fin d) : ((!(z i)) ≠ u i) ↔ ¬(z i ≠ u i) := by
    cases z i <;> cases u i <;> decide
  have hc : hammingDist z u + hammingDist (fun i ↦ !(z i)) u = d := by
    unfold hammingDist
    change (univ.filter (fun i ↦ z i ≠ u i)).card +
      (univ.filter (fun i ↦ (!(z i)) ≠ u i)).card = d
    rw [show univ.filter (fun i ↦ (!(z i)) ≠ u i) =
        univ.filter (fun i ↦ ¬(z i ≠ u i)) from filter_congr fun i _ ↦ hp i]
    simpa using card_filter_add_card_filter_not (s := (univ : Finset (Fin d)))
      (fun i ↦ z i ≠ u i)
  unfold imbalance
  omega

/-- For equal cube blocks the strict joint lower tail is exactly one
quarter of the mass off the two tie lines. -/
theorem hamming_equal_block_quadrants (d : ℕ) (u : Fin d → Bool) :
    4 * count (fun w : (Fin d → Bool) × (Fin d → Bool) ↦
      imbalance u w.1 + imbalance u w.2 < 0 ∧ imbalance u w.1 - imbalance u w.2 < 0) +
      count (fun w : (Fin d → Bool) × (Fin d → Bool) ↦
        imbalance u w.1 + imbalance u w.2 = 0 ∨ imbalance u w.1 - imbalance u w.2 = 0) =
        Fintype.card ((Fin d → Bool) × (Fin d → Bool)) := by
  apply equal_block_quadrants (Equiv.piCongrRight (fun _ : Fin d ↦ Equiv.boolNot))
  exact imbalance_flip u

/-- The exact unnormalized second moment of a fair cube block is d·2^d. -/
theorem sum_imbalance_sq (d : ℕ) (u : Fin d → Bool) :
    ∑ z, (imbalance u z) ^ 2 = (d : ℤ) * 2 ^ d := by
  induction d with
  | zero => simp [imbalance, hammingDist]
  | succ d ih =>
    obtain ⟨a, y, rfl⟩ : ∃ (a : Bool) (y : Fin d → Bool), u = Fin.cons a y :=
      ⟨u 0, Fin.tail u, (Fin.cons_self_tail u).symm⟩
    have hpair (z : Fin d → Bool) :
        (imbalance (Fin.cons a y) (Fin.cons false z)) ^ 2 +
        (imbalance (Fin.cons a y) (Fin.cons true z)) ^ 2 =
        2 * (imbalance y z) ^ 2 + 2 := by
      cases a <;> simp [imbalance, hammingDist_cons] <;> ring
    rw [sum_cube_succ, ← sum_add_distrib]
    simp_rw [hpair]
    rw [sum_add_distrib, ← mul_sum, ih]
    simp [pow_succ]
    ring

/-- The elementary tail estimate used for the unmatched coordinates.
Dividing by the size of the cube gives P(|imbalance|>L) ≤ d/L² for L>0. -/
theorem hamming_tail (d : ℕ) (u : Fin d → Bool) (L : ℤ) (hL : 0 ≤ L) :
    L ^ 2 * (count (fun z ↦ L < |imbalance u z|) : ℤ) ≤ (d : ℤ) * 2 ^ d := by
  classical
  rw [← sum_imbalance_sq d u]
  unfold count
  push_cast
  rw [mul_sum]
  apply sum_le_sum
  intro z _
  split_ifs with hz
  · simp only [mul_one]
    calc
      _ ≤ |imbalance u z| ^ 2 := by gcongr
      _ = _ := sq_abs _
  · simp [sq_nonneg]

end OMA.S_mo_338603.Critical
end

section
/-!
# Hamming-distance graphs away from the critical radius

Both zero-probability cases and the exclusion of an interior threshold
follow from uniform concentration of the sampled Hamming distances. We
prove this concentration by counting fixed-size samples through each
ordered pair and bounding the Hamming-ball size by its exponential moment.
The same sample-counting estimate, applied to antipodes, handles the upper
distance tail and the strictly supercritical phase.
-/

namespace OMA.S_mo_338603.Sparse

open Filter Finset
open scoped Topology Classical

/-- The sample contains a pair of distinct vertices satisfying the given relation. -/
def hasPair {d : ℕ} (r : Vertex d → Vertex d → Prop) (s : Finset (Vertex d)) : Prop :=
  ∃ v ∈ s, ∃ w ∈ s, v ≠ w ∧ r v w

/-- A violation of the lower distance band by two distinct sampled vertices. -/
def belowBand {d : ℕ} (c : ℝ) (s : Finset (Vertex d)) : Prop :=
  hasPair (fun v w ↦ (hammingDist v w : ℝ) < c * d) s

/-- Probability that a uniform fixed-size sample contains a pair with relation r. -/
noncomputable def pairProbability {d : ℕ} (r : Vertex d → Vertex d → Prop) (n : ℕ) : ℝ := by
  classical
  let samples := (univ : Finset (Vertex d)).powersetCard n
  exact ((samples.filter (hasPair r)).card : ℝ) / samples.card

/-- The finite probability of a lower-band violation in the same sample
space and with the same normalization as the source statement. -/
noncomputable def bandExceptionProbability (c : ℝ) (d n : ℕ) : ℝ := by
  classical
  let samples := (univ : Finset (Vertex d)).powersetCard n
  exact ((samples.filter (belowBand c)).card : ℝ) / samples.card

/-- A uniform lower concentration band for any fixed c below one half.
This is the only probabilistic input to the phase argument below. -/
def lowerBandConcentration (d : ℕ → ℕ) : Prop :=
  ∀ c : ℝ, 0 < c → c < 1 / 2 →
    Tendsto (fun n ↦ bandExceptionProbability c (d n) n) atTop (𝓝 0)

/-- Every potential edge in a sample clearing the lower band is absent. -/
theorem not_adj_of_band {α β c : ℝ} {d : ℕ} {s : Finset (Vertex d)}
    (hcut : β * (d : ℝ) ^ α ≤ c * d) (hband : ¬belowBand c s)
    {v w : Vertex d} (hv : v ∈ s) (hw : w ∈ s) : ¬Adj α β v w :=
  fun h ↦ hband ⟨v, hv, w, hw, hammingDist_pos.mp h.1, h.2.trans_le hcut⟩

/-- A Hamiltonian path on at least two vertices has a first edge.
When the entire sample clears the lower band, the cutoff excludes every
edge and the exact unoriented path count vanishes. -/
theorem pathCount_eq_zero_of_band {α β c : ℝ} {d : ℕ} {s : Finset (Vertex d)}
    (hs : 2 ≤ s.card) (hcut : β * (d : ℝ) ^ α ≤ c * d) (hband : ¬belowBand c s) :
    pathCount α β s = 0 := by
  classical
  let _ : IsEmpty {p : Fin s.card ≃ ↥s // pathOrdering α β s p} := ⟨by
    intro p
    have h := p.property 0 (by omega)
    exact not_adj_of_band hcut hband (p.val ⟨0, by omega⟩).property
      (p.val ⟨1, by omega⟩).property h⟩
  simp [pathCount]

/-- Any positive threshold for the number of paths has probability at
most that of violating the lower band. The result is valid even when no
samples of the given cardinality exist (both fractions use real division). -/
theorem pathProbability_le_band {α β c : ℝ} {d n t : ℕ} (hn : 2 ≤ n) (ht : 0 < t)
    (hcut : β * (d : ℝ) ^ α ≤ c * d) :
    pathProbability α β d n t ≤ bandExceptionProbability c d n := by
  classical
  let samples := (univ : Finset (Vertex d)).powersetCard n
  have hsub : samples.filter (fun s ↦ t ≤ pathCount α β s) ⊆ samples.filter (belowBand c) := by
    intro s h
    obtain ⟨hs, hp⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨hs, ?_⟩
    by_contra he
    have hcard : s.card = n := (mem_powersetCard.mp hs).2
    rw [pathCount_eq_zero_of_band (hcard ▸ hn) hcut he] at hp
    omega
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card hsub) (by positivity)

theorem pathProbability_nonneg (α β : ℝ) (d n t : ℕ) : 0 ≤ pathProbability α β d n t := by
  classical
  unfold pathProbability
  positivity

/-- Growth faster than log n implies growth to infinity. -/
theorem dimension_tendsto_atTop {d : ℕ → ℕ} (hd : growsFasterThanLog d) :
    Tendsto (fun n ↦ (d n : ℝ)) atTop atTop := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply tendsto_atTop.2
  intro b
  filter_upwards [hd.eventually_ge_atTop 1, hlog.eventually_ge_atTop (max b 1)] with n hn hnb
  have hpos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one
    ((le_max_right b 1).trans hnb)
  have hratio := (le_div_iff₀ hpos).mp hn
  linarith [le_max_left b 1]

/-- For fixed α<1 the cutoff is eventually at most d/4, for every
fixed coefficient β. -/
theorem eventually_quarter_cutoff {d : ℕ → ℕ} (hd : growsFasterThanLog d) {α : ℝ}
    (hα : α < 1) (β : ℝ) :
    ∀ᶠ n in atTop, β * (d n : ℝ) ^ α ≤ (1 / 4 : ℝ) * d n := by
  have hd' := dimension_tendsto_atTop hd
  have hdec : Tendsto (fun n ↦ β * (d n : ℝ) ^ (-(1 - α))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (sub_pos.mpr hα)).comp hd').const_mul β
  filter_upwards [hd'.eventually_gt_atTop 0,
    hdec.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with n hpos hsmall
  have he : (d n : ℝ) ^ α = (d n : ℝ) ^ (-(1-α)) * d n := by
    calc
      _ = (d n : ℝ) ^ (-(1-α) + 1) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add hpos, Real.rpow_one]
  rw [he, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hsmall.le hpos.le

/-- The sample-size-dependent path threshold may grow arbitrarily quickly,
provided it is eventually positive. -/
theorem zero_limit_of_cutoff {d t : ℕ → ℕ} {α β c : ℝ} (ht : ∀ᶠ n in atTop, 0 < t n)
    (hcut : ∀ᶠ n in atTop, β * (d n : ℝ) ^ α ≤ c * d n)
    (hband : Tendsto (fun n ↦ bandExceptionProbability c (d n) n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ pathProbability α β (d n) n (t n)) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun n ↦ pathProbability_nonneg _ _ _ _ _) _ hband
  filter_upwards [eventually_ge_atTop 2, ht, hcut] with n hn htn hc
  exact pathProbability_le_band hn htn hc

/-- Both fixed-parameter subcritical cases, including the first and second
questions as the thresholds t(n)=1 and t(n)=n^C. -/
theorem subcritical_zero_limit {d t : ℕ → ℕ} (hd : growsFasterThanLog d)
    (hband : lowerBandConcentration d) {α β : ℝ} (hβ : 0 < β)
    (hphase : α < 1 ∨ (α = 1 ∧ β < 1 / 2)) (ht : ∀ᶠ n in atTop, 0 < t n) :
    Tendsto (fun n ↦ pathProbability α β (d n) n (t n)) atTop (𝓝 0) := by
  rcases hphase with hα | ⟨rfl,hβ'⟩
  · exact zero_limit_of_cutoff ht (eventually_quarter_cutoff hd hα β)
      (hband (1/4) (by norm_num) (by norm_num))
  · exact zero_limit_of_cutoff ht (Eventually.of_forall (fun n ↦ by simp))
      (hband β hβ hβ')

/-- The first two limits at the exact thresholds appearing in the source. -/
theorem subcritical_path_limits {d : ℕ → ℕ} (hd : growsFasterThanLog d)
    (hband : lowerBandConcentration d) {α β : ℝ} (hβ : 0 < β)
    (hphase : α < 1 ∨ (α = 1 ∧ β < 1 / 2)) :
    Tendsto (fun n ↦ pathProbability α β (d n) n 1) atTop (𝓝 0) ∧
    ∀ C : ℕ, 0 < C →
      Tendsto (fun n ↦ pathProbability α β (d n) n (n ^ C)) atTop (𝓝 0) := by
  constructor
  · exact subcritical_zero_limit hd hband hβ hphase
      (Eventually.of_forall (fun _ ↦ Nat.zero_lt_one))
  · intro C _
    apply subcritical_zero_limit hd hband hβ hphase
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact pow_pos hn C

/-- A threshold strictly between zero and one contradicts the zero limit
at the midpoint between the proposed threshold and one. -/
theorem noInteriorThreshold_of_zero_limits {d : ℕ → ℕ} {β : ℝ}
    (hzero : ∀ α ∈ Set.Ioo (0 : ℝ) 1,
      Tendsto (fun n ↦ pathProbability α β (d n) n 1) atTop (𝓝 0)) :
    ¬hasInteriorThreshold d β := by
  rintro ⟨a, ha, _, hsuccess⟩
  let b := (a + 1) / 2
  have hb : b ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [b]; linarith [ha.1],
    by dsimp [b]; linarith [ha.2]⟩
  have hba : b ∈ Set.Ioc a 1 := ⟨by dsimp [b]; linarith [ha.2], hb.2.le⟩
  have h := tendsto_nhds_unique (hzero b hb) (hsuccess b hba)
  norm_num at h

theorem noInteriorThreshold_of_band {d : ℕ → ℕ} {β : ℝ} (hd : growsFasterThanLog d)
    (hβ : 0 < β) (hband : lowerBandConcentration d) : ¬hasInteriorThreshold d β :=
  noInteriorThreshold_of_zero_limits fun _ hα ↦
    subcritical_zero_limit hd hband hβ (Or.inl hα.2)
      (Eventually.of_forall (fun _ ↦ Nat.zero_lt_one))

/-- The exact exponential moment over all 2^d cube vertices. -/
private theorem cube_exponential_sum (d : ℕ) (u : Vertex d) (tilt : ℝ) :
    ∑ w : Vertex d, Real.exp (tilt * ((d : ℝ) - 2 * hammingDist w u)) =
      (2 * Real.cosh tilt) ^ d := by
  induction d with
  | zero => simp [hammingDist]
  | succ d ih =>
    obtain ⟨b, v, rfl⟩ : ∃ (b : Bool) (v : Vertex d), u = Fin.cons b v :=
      ⟨u 0, Fin.tail u, (Fin.cons_self_tail u).symm⟩
    have pair (z : Vertex d) :
        Real.exp (tilt * (((d + 1 : ℕ) : ℝ) - 2 * hammingDist
          (Fin.cons (α := fun _ : Fin (d+1) ↦ Bool) false z) (Fin.cons b v))) +
        Real.exp (tilt * (((d + 1 : ℕ) : ℝ) - 2 * hammingDist
          (Fin.cons (α := fun _ : Fin (d+1) ↦ Bool) true z) (Fin.cons b v))) =
        (2 * Real.cosh tilt) * Real.exp (tilt * ((d : ℝ) - 2 * hammingDist z v)) := by
      have hp (x : ℝ) :
          Real.exp (tilt * (x + 1)) + Real.exp (tilt * (x - 1)) =
          (2 * Real.cosh tilt) * Real.exp (tilt*x) := by
        rw [mul_add, mul_sub, mul_one, sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.cosh_eq]
        ring
      cases b <;> simp only [Critical.hammingDist_cons, if_true, if_false, Bool.false_eq_true,
        Bool.true_eq_false, Nat.cast_add, Nat.cast_one, zero_add] <;>
        convert hp ((d : ℝ) - 2 * hammingDist z v) using 1 <;> ring_nf
    rw [Critical.sum_cube_succ, ← sum_add_distrib]
    simp_rw [pair]
    rw [← mul_sum, ih, pow_succ, mul_comm]

/-- A Hamming ball of radius cd has uniform mass at most
exp(-d(1-2c)^2/2). This Chernoff estimate includes both parities of d. -/
theorem hamming_ball_count_bound (d : ℕ) (u : Vertex d) {c : ℝ} (hc : c < 1/2) :
    (((univ : Finset (Vertex d)).filter (fun w ↦ (hammingDist u w : ℝ) < c*d)).card : ℝ) ≤
      2 ^ d * Real.exp (-((1-2*c)^2/2) * d) := by
  classical
  let a := 1 - 2*c
  have ha : 0 < a := by dsimp [a]; linarith
  let B := (univ : Finset (Vertex d)).filter (fun w ↦ (hammingDist u w : ℝ) < c*d)
  have hpoint (w : Vertex d) (hw : w ∈ B) :
      Real.exp (a^2 * d) ≤ Real.exp (a * ((d : ℝ) - 2*hammingDist w u)) := by
    have hw' := (mem_filter.mp hw).2
    rw [hammingDist_comm w u]
    apply Real.exp_le_exp.mpr
    rw [pow_two, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ ha.le
    dsimp [a]
    linarith
  have hsum : (B.card : ℝ) * Real.exp (a^2 * d) ≤ (2 * Real.cosh a)^d := by
    calc
      _ = ∑ _ ∈ B, Real.exp (a^2 * d) := by simp
      _ ≤ ∑ w ∈ B, Real.exp (a * ((d : ℝ) - 2*hammingDist w u)) := sum_le_sum hpoint
      _ ≤ ∑ w : Vertex d, Real.exp (a * ((d : ℝ) - 2*hammingDist w u)) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ (Real.exp_pos _).le)
      _ = _ := cube_exponential_sum d u a
  have hcos : (2 * Real.cosh a)^d ≤ 2 ^ d * Real.exp ((a^2/2) * d) := by
    rw [mul_pow, mul_comm (a^2/2) (d : ℝ), Real.exp_nat_mul]
    gcongr
    exact Real.cosh_le_exp_half_sq a
  change (B.card : ℝ) ≤ 2 ^ d * Real.exp (-(a^2/2) * d)
  apply (mul_le_mul_iff_left₀ (Real.exp_pos (a^2 * d))).mp
  calc
    _ ≤ 2 ^ d * Real.exp ((a^2/2) * d) := by simpa [mul_comm] using hsum.trans hcos
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Count the n-subsets containing some ordered bad pair by summing,
for every pair, the number of subsets containing its two endpoints. -/
private theorem sample_pair_count {d n : ℕ} (hn : 2 ≤ n) (r : Vertex d → Vertex d → Prop) :
    (((univ : Finset (Vertex d)).powersetCard n).filter (hasPair r)).card ≤
    ∑ v : Vertex d, ((univ : Finset (Vertex d)).filter
      (r v)).card * (2^d-2).choose (n-2) := by
  classical
  let U := (univ : Finset (Vertex d))
  let S := U.powersetCard n
  let E := fun v : Vertex d ↦ U.filter fun w ↦ v ≠ w ∧ r v w
  let T := fun v w : Vertex d ↦ S.filter ({v,w} ⊆ ·)
  have hc : U.card = 2^d := by simp [U, Vertex]
  have hsub : S.filter (hasPair r) ⊆ U.biUnion (fun v ↦ (E v).biUnion (T v)) := by
    intro s hs
    obtain ⟨hs, v, hv, w, hw, hne, hr⟩ := mem_filter.mp hs
    have hp : ({v,w} : Finset (Vertex d)) ⊆ s :=
      insert_subset_iff.mpr ⟨hv, singleton_subset_iff.mpr hw⟩
    exact mem_biUnion.mpr ⟨v, mem_univ _, mem_biUnion.mpr
      ⟨w, mem_filter.mpr ⟨mem_univ _, hne, hr⟩, mem_filter.mpr ⟨hs, hp⟩⟩⟩
  have hcount (v w : Vertex d) (hw : w ∈ E v) : (T v w).card = (2^d-2).choose (n-2) := by
    have hne := (mem_filter.mp hw).2.1
    have hp : ({v,w} : Finset (Vertex d)).card = 2 := card_pair hne
    simpa [T, S, hp, hc] using
      card_filter_powersetCard_subset ({v,w} : Finset (Vertex d)) U n (subset_univ _) (hp ▸ hn)
  calc
    _ ≤ _ := card_le_card hsub
    _ ≤ ∑ v ∈ U, ((E v).biUnion (T v)).card := card_biUnion_le
    _ ≤ ∑ v ∈ U, ∑ w ∈ E v, (T v w).card := sum_le_sum fun _ _ ↦ card_biUnion_le
    _ = ∑ v ∈ U, (E v).card * (2^d-2).choose (n-2) := by
      apply sum_congr rfl
      intro v _
      exact sum_const_nat (fun w hw ↦ hcount v w hw)
    _ ≤ _ := by
      apply sum_le_sum
      intro v _
      apply Nat.mul_le_mul_right
      apply card_le_card
      exact monotone_filter_right U (fun _ _ h ↦ h.2)

/-- The two-point inclusion identity, with denominators cleared. -/
private theorem pair_choose_identity (N n : ℕ) (hN : 2 ≤ N) (hn : 2 ≤ n) :
    N*(N-1)*(N-2).choose (n-2) = n*(n-1)*N.choose n := by
  have h₀ := Nat.add_one_mul_choose_eq (N-2) (n-2)
  have h₁ := Nat.add_one_mul_choose_eq (N-1) (n-1)
  rw [show N-2+1=N-1 by omega, show n-2+1=n-1 by omega] at h₀
  rw [show N-1+1=N by omega, show n-1+1=n by omega] at h₁
  calc
    _ = N*((N-1)*(N-2).choose (n-2)) := by ring
    _ = (N*((N-1).choose (n-1)))*(n-1) := by rw [h₀]; ring
    _ = _ := by rw [h₁]; ring

/-- The exact without-replacement sample satisfies the pairwise union
bound with finite-population correction at most two. -/
theorem pairProbability_le {d n : ℕ} (hn : 2 ≤ n) (r : Vertex d → Vertex d → Prop)
    {q : ℝ} (hq : 0 ≤ q) (hrow : ∀ v, ((univ.filter (r v)).card : ℝ) ≤ 2 ^ d * q) :
    pairProbability r n ≤ 2 * (n : ℝ)^2 * q := by
  classical
  let U := (univ : Finset (Vertex d))
  let S := U.powersetCard n
  let N := 2^d
  let D := N.choose n
  let K := (N-2).choose (n-2)
  have hU : U.card = N := by simp [U,N,Vertex]
  have hS : S.card = D := by simp [S, D, hU]
  change ((S.filter (hasPair r)).card : ℝ) / S.card ≤ 2 * (n : ℝ)^2 * q
  by_cases hnN : n ≤ N
  · have hD : 0 < D := Nat.choose_pos hnN
    have hN : 2 ≤ N := hn.trans hnN
    have hid := pair_choose_identity N n hN hn
    have hK : N^2*K ≤ 2*n^2*D := by
      calc
        _ = N*N*K := by ring
        _ ≤ N*(2*(N-1))*K := by gcongr; omega
        _ = 2*(N*(N-1)*(N-2).choose (n-2)) := by dsimp [K]; ring
        _ = 2*(n*(n-1))*D := by dsimp [D]; rw [hid]; ring
        _ ≤ 2*n^2*D := by rw [pow_two]; gcongr; omega
    have hab : ((S.filter (hasPair r)).card : ℝ) ≤
        ∑ v : Vertex d, ((((univ : Finset (Vertex d)).filter
          (r v)).card : ℝ) * (K : ℝ)) := by
      exact_mod_cast sample_pair_count hn r
    have htot : ((S.filter (hasPair r)).card : ℝ) ≤ (N : ℝ)^2 * (K : ℝ) * q := by
      calc
        _ ≤ _ := hab
        _ ≤ ∑ _ : Vertex d, (((N : ℝ) * q) * K) := by
          apply sum_le_sum
          intro v _
          apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg K)
          simpa [N] using hrow v
        _ = _ := by
          have hcU : Fintype.card (Vertex d) = N := by simpa [U] using hU
          simp [hcU]; ring
    rw [hS, div_le_iff₀ (by exact_mod_cast hD : 0 < (D : ℝ))]
    calc
      _ ≤ _ := htot
      _ ≤ (2*(n : ℝ)^2 * D)*q := mul_le_mul_of_nonneg_right (by exact_mod_cast hK) hq
      _ = _ := by ring
  · have hzero : S = ∅ := powersetCard_eq_empty.mpr (by simpa [hU] using lt_of_not_ge hnN)
    simp [hzero]
    positivity

theorem bandExceptionProbability_le (d n : ℕ) (hn : 2 ≤ n) {c : ℝ} (hc : c < 1/2) :
    bandExceptionProbability c d n ≤ 2 * (n : ℝ)^2 * Real.exp (-((1-2*c)^2/2) * d) :=
  pairProbability_le hn _ (Real.exp_pos _).le (fun v ↦ hamming_ball_count_bound d v hc)

/-- The exponential Hamming-ball probability dominates every fixed
polynomial in n when the dimension grows faster than log n. -/
private theorem exponential_pair_bound_vanishes {d : ℕ → ℕ} (hd : growsFasterThanLog d)
    {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ 2 * (n : ℝ)^2 * Real.exp (-a * d n)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have htop : Tendsto (fun n : ℕ ↦ (2 : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply squeeze_zero' (Eventually.of_forall (fun n ↦ by positivity)) _ htop
  filter_upwards [hd.eventually_ge_atTop (3/a), hlog.eventually_gt_atTop 0,
    eventually_ge_atTop 1] with n hratio hlogp hn
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hdim := (le_div_iff₀ hlogp).mp hratio
  have hdl : 3 * Real.log (n : ℝ) ≤ a * d n := by
    have hmul := mul_le_mul_of_nonneg_left hdim ha.le
    field_simp [ha.ne'] at hmul
    linarith
  have hexp := Real.exp_le_exp.mpr (show -a * (d n : ℝ) ≤ -(3 * Real.log (n : ℝ)) by linarith)
  have hnorm : Real.exp (-(3 * Real.log (n : ℝ))) = ((n : ℝ)^3)⁻¹ := by
    rw [Real.exp_neg, show 3 * Real.log (n : ℝ) = (3 : ℕ) * Real.log (n : ℝ) by norm_num,
      Real.exp_nat_mul, Real.exp_log hnR]
  calc
    _ ≤ 2 * (n : ℝ)^2 * ((n : ℝ)^3)⁻¹ := by rw [← hnorm]; gcongr
    _ = 2 / n := by field_simp

/-- Fixed-size lower concentration, proved from the actual sampling rule. -/
theorem lowerBandConcentration_of_growth {d : ℕ → ℕ} (hd : growsFasterThanLog d) :
    lowerBandConcentration d := by
  intro c _ hc
  have ha : 0 < (1 - 2*c)^2/2 := by
    have h : 0 < 1 - 2*c := by linarith
    positivity
  apply squeeze_zero' (Eventually.of_forall (fun n ↦ by
    unfold bandExceptionProbability
    positivity)) _ (exponential_pair_bound_vanishes hd ha)
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact bandExceptionProbability_le (d n) n hn hc

/-- Both subcritical limits without any probabilistic hypotheses. -/
theorem subcritical_path_limits_of_growth {d : ℕ → ℕ} (hd : growsFasterThanLog d)
    {α β : ℝ} (hβ : 0 < β) (hphase : α < 1 ∨ (α = 1 ∧ β < 1 / 2)) :
    Tendsto (fun n ↦ pathProbability α β (d n) n 1) atTop (𝓝 0) ∧
    ∀ C : ℕ, 0 < C →
      Tendsto (fun n ↦ pathProbability α β (d n) n (n ^ C)) atTop (𝓝 0) :=
  subcritical_path_limits hd (lowerBandConcentration_of_growth hd) hβ hphase

/-- The third question in the source holds unconditionally. -/
theorem noInteriorThreshold_of_growth {d : ℕ → ℕ} {β : ℝ} (hd : growsFasterThanLog d)
    (hβ : 0 < β) : ¬hasInteriorThreshold d β :=
  noInteriorThreshold_of_band hd hβ (lowerBandConcentration_of_growth hd)

/-- Complementing all bits exchanges excess and deficient distances. The
strict slack 1-β<c handles equality at the source's strict edge cutoff. -/
private theorem upper_row_bound {d : ℕ} (hd : 0 < d) (u : Vertex d) {β c : ℝ}
    (hβc : 1 - β < c) (hc : c < 1/2) :
    (((univ : Finset (Vertex d)).filter
      (fun w ↦ β * d ≤ (hammingDist u w : ℝ))).card : ℝ) ≤
        2 ^ d * Real.exp (-((1-2*c)^2/2) * d) := by
  classical
  let flip : Vertex d ≃ Vertex d := Equiv.piCongrRight fun _ : Fin d ↦ Equiv.boolNot
  have hsub : ((univ : Finset (Vertex d)).filter
      (fun w ↦ β * d ≤ (hammingDist u w : ℝ))).card ≤
      ((univ : Finset (Vertex d)).filter (fun w ↦ (hammingDist u w : ℝ) < c*d)).card := by
    apply card_le_card_of_injOn flip _ flip.injective.injOn
    intro w hw
    have hh := Critical.imbalance_flip u w
    unfold Critical.imbalance at hh
    have hi : hammingDist u (flip w) + hammingDist u w = d := by
      change hammingDist u (fun i ↦ !(w i)) + hammingDist u w = d
      rw [hammingDist_comm u _, hammingDist_comm u w]
      omega
    have hr : (hammingDist u (flip w) : ℝ) + hammingDist u w = d := by exact_mod_cast hi
    have hw' := (mem_filter.mp hw).2
    have hmul := mul_lt_mul_of_pos_right hβc (by exact_mod_cast hd : 0 < (d : ℝ))
    exact mem_filter.mpr ⟨mem_univ _, by linarith⟩
  exact le_trans (by exact_mod_cast hsub) (hamming_ball_count_bound d u hc)

/-- With probability tending to one every pair is strictly below βd
when β is fixed above one half. -/
theorem upperBandConcentration_of_growth {d : ℕ → ℕ} (hd : growsFasterThanLog d)
    {β : ℝ} (hβ : 1/2 < β) :
    Tendsto (fun n ↦ pairProbability
      (fun v w : Vertex (d n) ↦ β * d n ≤ (hammingDist v w : ℝ)) n) atTop (𝓝 0) := by
  let c := (1 - β + 1/2) / 2
  have hl : 1 - β < c := by dsimp [c]; linarith
  have hc : c < 1/2 := by dsimp [c]; linarith
  have hpos : 0 < (1-2*c)^2/2 := by
    have : 0 < 1-2*c := by linarith
    positivity
  apply squeeze_zero' (Eventually.of_forall (fun n ↦ by unfold pairProbability; positivity))
    _ (exponential_pair_bound_vanishes hd hpos)
  filter_upwards [eventually_ge_atTop 2, (dimension_tendsto_atTop hd).eventually_gt_atTop 0]
    with n hn hdn
  exact pairProbability_le hn _ (Real.exp_pos _).le
    (fun v ↦ upper_row_bound (by exact_mod_cast hdn) v hl hc)

/-- In a complete sampled graph every ordering of the vertices is a path.
There are s.card! orderings and exactly two orientations per path. -/
theorem complete_pathCount {d : ℕ} (s : Finset (Vertex d)) {α β : ℝ} (hs : 2 ≤ s.card)
    (hfull : ∀ v ∈ s, ∀ w ∈ s, v ≠ w → Adj α β v w) :
    pathCount α β s = s.card.factorial / 2 := by
  classical
  have hall (p : Fin s.card ≃ ↥s) : pathOrdering α β s p := by
    intro i hi
    let a : Fin s.card := ⟨i, by omega⟩
    let b : Fin s.card := ⟨i+1, hi⟩
    apply hfull _ (p a).property _ (p b).property
    intro h
    have hab : a = b := p.injective (Subtype.ext h)
    have he := congrArg Fin.val hab
    dsimp [a,b] at he
    omega
  have e : Fin s.card ≃ ↥s := (Fintype.equivFinOfCardEq (by simp : Fintype.card ↥s = s.card)).symm
  have hcard : Nat.card {p : Fin s.card ≃ ↥s // pathOrdering α β s p} = s.card.factorial := by
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv hall), Nat.card_eq_fintype_card,
      Fintype.card_equiv e, Fintype.card_fin]
  simp only [pathCount, if_neg (show ¬s.card ≤ 1 by omega), hcard]

/-- Half of n! eventually exceeds n^C for every fixed C. -/
theorem factorial_half_dominates (C : ℕ) :
    ∀ᶠ n in atTop, n^C ≤ n.factorial / 2 := by
  filter_upwards [eventually_ge_atTop (4*C+8)] with n hn
  let m := n/2
  have hm : 4 ≤ m := by dsimp [m]; omega
  have hsq : n ≤ m^2 := by
    have hr : n ≤ 2*m+1 := by dsimp [m]; omega
    nlinarith [Nat.mul_le_mul_right m hm]
  have he : 2*(C+1) ≤ n - m := by dsimp [m]; omega
  have hfac : m^(n-m) ≤ n.factorial := by
    have hl : 1 * m^(n-m) ≤ m.factorial * m^(n-m) :=
      Nat.mul_le_mul_right _ (Nat.factorial_pos m)
    have h₁ : m^(n-m) ≤ m.factorial * m^(n-m) := by simpa using hl
    exact h₁.trans (Nat.factorial_mul_pow_sub_le_factorial (Nat.div_le_self n 2))
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2
  calc
    n^C * 2 ≤ n^(C+1) := by rw [pow_succ]; gcongr; omega
    _ ≤ (m^2)^(C+1) := Nat.pow_le_pow_left hsq _
    _ = m^(2*(C+1)) := (pow_mul _ _ _).symm
    _ ≤ m^(n-m) := Nat.pow_le_pow_right (by omega) he
    _ ≤ _ := hfac

/-- Under d/log n→∞ the fixed-size sample space is eventually nonempty. -/
theorem eventually_sample_feasible {d : ℕ → ℕ} (hd : growsFasterThanLog d) :
    ∀ᶠ n in atTop, n ≤ 2 ^ d n := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hd.eventually_ge_atTop (1/Real.log 2), hlog.eventually_gt_atTop 0,
    eventually_ge_atTop 1] with n hratio hlogn hn
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbound := (le_div_iff₀ hlogn).mp hratio
  have h : Real.log (n : ℝ) ≤ (d n : ℝ) * Real.log 2 := by
    field_simp [htwo.ne'] at hbound
    linarith
  have hx := Real.exp_le_exp.mpr h
  rw [Real.exp_log (by exact_mod_cast hn : 0 < (n : ℝ)), Real.exp_nat_mul,
    Real.exp_log (by norm_num : 0 < (2 : ℝ))] at hx
  exact_mod_cast hx

private theorem dense_probability_lower {β : ℝ} {d n t : ℕ} (hn : 2 ≤ n) (hnN : n ≤ 2^d)
    (ht : t ≤ n.factorial / 2) :
    1 - pairProbability (fun v w : Vertex d ↦ β*d ≤ (hammingDist v w : ℝ)) n ≤
      pathProbability 1 β d n t := by
  classical
  let S := (univ : Finset (Vertex d)).powersetCard n
  let bad := hasPair (fun v w : Vertex d ↦ β*d ≤ (hammingDist v w : ℝ))
  let good := fun s : Finset (Vertex d) ↦ t ≤ pathCount 1 β s
  have hpos : 0 < S.card := by
    simpa [S, Vertex] using Nat.choose_pos hnN
  have hsub : S.filter (fun s ↦ ¬good s) ⊆ S.filter bad := by
    intro s hs
    obtain ⟨hs,hg⟩ := mem_filter.mp hs
    refine mem_filter.mpr ⟨hs, ?_⟩
    by_contra hE
    have hsc : s.card = n := (mem_powersetCard.mp hs).2
    have hfull : ∀ v ∈ s, ∀ w ∈ s, v ≠ w → Adj 1 β v w := by
      intro v hv w hw hvw
      refine ⟨hammingDist_pos.mpr hvw, ?_⟩
      rw [Real.rpow_one]
      exact lt_of_not_ge (fun h ↦ hE ⟨v,hv,w,hw,hvw,h⟩)
    apply hg
    simpa [good, complete_pathCount s (hsc ▸ hn) hfull, hsc] using ht
  have hsum : S.card ≤ (S.filter good).card + (S.filter bad).card := by
    rw [← card_filter_add_card_filter_not (s := S) good]
    exact Nat.add_le_add_left (card_le_card hsub) _
  change 1 - ((S.filter bad).card : ℝ) / S.card ≤ ((S.filter good).card : ℝ) / S.card
  rw [sub_div' (by exact_mod_cast hpos.ne' : (S.card : ℝ) ≠ 0), div_le_div_iff_of_pos_right
    (by exact_mod_cast hpos : (0 : ℝ) < S.card)]
  have hh : (S.card : ℝ) ≤ (S.filter good).card + (S.filter bad).card := by exact_mod_cast hsum
  linarith

private theorem pathProbability_le_one (α β : ℝ) (d n t : ℕ) :
    pathProbability α β d n t ≤ 1 := by
  classical
  unfold pathProbability
  exact div_le_one_of_le₀ (by exact_mod_cast card_filter_le _ _) (by positivity)

/-- In the supercritical regime a complete graph supports any threshold
up to n!/2. -/
theorem supercritical_one_limit {d t : ℕ → ℕ} (hd : growsFasterThanLog d) {β : ℝ}
    (hβ : 1/2 < β) (ht : ∀ᶠ n in atTop, t n ≤ n.factorial / 2) :
    Tendsto (fun n ↦ pathProbability 1 β (d n) n (t n)) atTop (𝓝 1) := by
  have hbad := upperBandConcentration_of_growth hd hβ
  have hlow := (tendsto_const_nhds (x := (1 : ℝ))).sub hbad
  simp only [sub_zero] at hlow
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds _
    (Eventually.of_forall fun n ↦ pathProbability_le_one 1 β (d n) n (t n))
  filter_upwards [eventually_ge_atTop 2, eventually_sample_feasible hd, ht] with n hn hN htn
  exact dense_probability_lower hn hN htn

/-- Both source probabilities tend to one for every fixed β>1/2 at α=1. -/
theorem supercritical_path_limits_of_growth {d : ℕ → ℕ} (hd : growsFasterThanLog d)
    {β : ℝ} (hβ : 1/2 < β) :
    Tendsto (fun n ↦ pathProbability 1 β (d n) n 1) atTop (𝓝 1) ∧
    ∀ C : ℕ, 0 < C →
      Tendsto (fun n ↦ pathProbability 1 β (d n) n (n ^ C)) atTop (𝓝 1) := by
  constructor
  · apply supercritical_one_limit hd hβ
    simpa using factorial_half_dominates 0
  · intro C _
    exact supercritical_one_limit hd hβ (factorial_half_dominates C)

end OMA.S_mo_338603.Sparse
end

section
/-! # Strict half-cube overlap for two arbitrary centers -/

namespace OMA.S_mo_338603.Overlap

open Finset
open scoped Classical

abbrev Cube (d : ℕ) := Fin d → Bool

def weight {d : ℕ} (x : Cube d) : ℤ := Critical.imbalance (fun _ ↦ false) x

private theorem imbalance_cons {d : ℕ} (a b : Bool) (v x : Cube d) :
    Critical.imbalance (Fin.cons a v) (Fin.cons b x) =
      Critical.imbalance v x + (if a = b then -1 else 1) := by
  cases a <;> cases b <;> simp [Critical.imbalance, Critical.hammingDist_cons] <;> omega

private theorem weight_cons {d : ℕ} (b : Bool) (x : Cube d) :
    weight (Fin.cons b x) = weight x + (if b then 1 else -1) := by
  have h : (fun _ : Fin (d+1) ↦ false) =
      Fin.cons false (fun _ : Fin d ↦ false) := by ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
  unfold weight
  rw [h, imbalance_cons]
  cases b <;> simp

/-- Distribution of the centered distance pair, expressed using independent
uniform blocks for the coordinates where the centers agree or disagree. -/
def blockSum (a b : ℕ) (f : ℤ → ℤ → ℝ) : ℝ :=
  ∑ x : Cube a, ∑ y : Cube b, f (weight x + weight y) (weight x - weight y)

private theorem blockSum_left (a b : ℕ) (f : ℤ → ℤ → ℝ) :
    blockSum (a+1) b f = blockSum a b (fun s t ↦ f (s-1) (t-1) + f (s+1) (t+1)) := by
  unfold blockSum
  rw [Critical.sum_cube_succ, ←sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro y _
  simp only [weight_cons, Bool.false_eq_true, if_false, if_true]
  ring_nf

private theorem blockSum_right (a b : ℕ) (f : ℤ → ℤ → ℝ) :
    blockSum a (b+1) f = blockSum a b (fun s t ↦ f (s-1) (t+1) + f (s+1) (t-1)) := by
  unfold blockSum
  apply sum_congr rfl
  intro x _
  rw [Critical.sum_cube_succ, ←sum_add_distrib]
  apply sum_congr rfl
  intro y _
  simp only [weight_cons, Bool.false_eq_true, if_false, if_true]
  ring_nf

/-- No enumeration of cube vertices is needed: the two-center statistic
depends only on the Hamming distance. -/
theorem two_center_sum {d : ℕ} (u v : Cube d) (f : ℤ → ℤ → ℝ) :
    ∑ z : Cube d, f (Critical.imbalance u z) (Critical.imbalance v z) =
      blockSum (d-hammingDist u v) (hammingDist u v) f := by
  induction d generalizing f with
  | zero =>
    have hw (z : Cube 0) : weight z = 0 := by simp [weight, Critical.imbalance, hammingDist]
    have hz : hammingDist u v = 0 := by simp [hammingDist]
    rw [hz]
    change _ = ∑ x : Cube 0, ∑ y : Cube 0, f (weight x+weight y) (weight x-weight y)
    simp only [hw, zero_add, sub_zero]
    simp [hammingDist, Critical.imbalance, Cube]
  | succ d ih =>
    obtain ⟨p, u, rfl⟩ : ∃ (a : Bool) (x : Cube d), u = Fin.cons a x :=
      ⟨u 0, Fin.tail u, (Fin.cons_self_tail u).symm⟩
    obtain ⟨q, v, rfl⟩ : ∃ (a : Bool) (x : Cube d), v = Fin.cons a x :=
      ⟨v 0, Fin.tail v, (Fin.cons_self_tail v).symm⟩
    have hle : hammingDist u v ≤ d := by simpa using hammingDist_le_card_fintype (x := u) (y := v)
    rw [Critical.sum_cube_succ, ←sum_add_distrib]
    cases p <;> cases q <;>
      simp only [Critical.hammingDist_cons, imbalance_cons, if_true, if_false,
        Bool.false_eq_true, Bool.true_eq_false, zero_add, Nat.one_add,
        Nat.succ_sub_succ_eq_sub, show d+1-hammingDist u v = (d-hammingDist u v)+1 by omega]
    all_goals first | rw [blockSum_left, ←ih u v] | rw [blockSum_right, ←ih u v]
    all_goals apply sum_congr rfl; intro z _; ring_nf

/-- An atom of any centered cube of dimension d≥2m is at most
1/sqrt(m+1). We keep the unnormalized version for use inside double sums. -/
private theorem choose_uniform (m d : ℕ) (hd : 2*m ≤ d) (j : ℕ) :
    (d.choose j : ℝ) ≤ 2^d / Real.sqrt (m+1) := by
  have hs : 0 < Real.sqrt (m+1) := by positivity
  induction d, hd using Nat.le_induction generalizing j with
  | base =>
    have h := Critical.binomial_atom_sq_bound m j
    have hr : ((m : ℝ)+1) * (((2*m).choose j : ℕ) : ℝ)^2 ≤ (16 : ℝ)^m := by exact_mod_cast h
    have h16 : (16 : ℝ)^m = ((2 : ℝ)^(2*m))^2 := by
      rw [←pow_mul, mul_right_comm, pow_mul]
      norm_num
    rw [h16] at hr
    apply (le_div_iff₀ hs).mpr
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith
  | succ d hd ih =>
    cases j with
    | zero =>
      have h := ih 0
      simp only [Nat.choose_zero_right, Nat.cast_one] at h ⊢
      rw [pow_succ]
      calc
        _ ≤ (2 : ℝ)^d / Real.sqrt (m+1) := h
        _ ≤ _ := by gcongr; linarith [show 0 < (2:ℝ)^d by positivity]
    | succ j =>
      rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ]
      calc
        _ ≤ (2 : ℝ)^d / Real.sqrt (m+1) + (2 : ℝ)^d / Real.sqrt (m+1) :=
          add_le_add (ih j) (ih (j+1))
        _ = _ := by ring

private theorem weight_atom (m d : ℕ) (hd : 2*m ≤ d) (k : ℤ) :
    (Critical.count (fun z : Cube d ↦ weight z = k) : ℝ) ≤ 2^d / Real.sqrt (m+1) := by
  classical
  by_cases h : ∃ z : Cube d, weight z = k
  · obtain ⟨z, hz⟩ := h
    let r := hammingDist z (fun _ ↦ false)
    have hiff (w : Cube d) : weight w = k ↔ hammingDist w (fun _ ↦ false) = r := by
      unfold weight Critical.imbalance at hz ⊢
      dsimp [r]
      omega
    simp_rw [hiff, Critical.count_hamming_shell]
    exact choose_uniform m d hd r
  · have hfalse (z : Cube d) : ¬weight z = k := fun he ↦ h ⟨z, he⟩
    simp [Critical.count, hfalse]
    positivity

private def negBoth (s t : ℤ) : ℝ := if s < 0 ∧ t < 0 then 1 else 0

/-- The fraction of all vertices strictly inside both half-distance balls,
before excluding the two centers. -/
noncomputable def jointFraction (a b : ℕ) : ℝ := blockSum a b negBoth / 2^(a+b)

private def atom (s k : ℤ) : ℝ := if s = k then 1 else 0
private noncomputable def atomSum (d : ℕ) (k : ℤ) : ℝ := ∑ x : Cube d, atom (weight x) k

private theorem atomSum_bound (m d : ℕ) (hd : 2*m ≤ d) (k : ℤ) :
    atomSum d k ≤ 2^d / Real.sqrt (m+1) := by
  classical
  simpa [atomSum, atom, Critical.count, Nat.cast_sum] using weight_atom m d hd k

/-- Swapping the status of one coordinate changes the joint ball count
only when the old coordinates are exactly on the two middle shells. -/
private theorem step_point (x y : ℤ) :
    (negBoth (x+y-1) (x-y-1) + negBoth (x+y+1) (x-y+1)) -
    (negBoth (x+y-1) (x-y+1) + negBoth (x+y+1) (x-y-1)) =
    (atom x (-1) + atom x 0) * atom y 0 := by
  unfold negBoth atom
  split_ifs <;> norm_num <;> omega

private theorem step_identity (a b : ℕ) :
    blockSum (a+1) b negBoth - blockSum a (b+1) negBoth =
      (atomSum a (-1) + atomSum a 0) * atomSum b 0 := by
  rw [blockSum_left, blockSum_right]
  unfold blockSum atomSum
  rw [←sum_sub_distrib, ←sum_add_distrib, sum_mul]
  apply sum_congr rfl
  intro x _
  rw [←sum_sub_distrib, mul_sum]
  exact sum_congr rfl (fun y _ ↦ step_point (weight x) (weight y))

private theorem step_bound (m a b : ℕ) (ha : 2*m ≤ a) (hb : 2*m ≤ b) :
    |jointFraction (a+1) b - jointFraction a (b+1)| ≤ 1 / (m+1 : ℝ) := by
  have hs : 0 < Real.sqrt (m+1) := by positivity
  have hx : 0 ≤ atomSum b 0 := by unfold atomSum atom; positivity
  have hleft : 0 ≤ atomSum a (-1) + atomSum a 0 := by unfold atomSum atom; positivity
  unfold jointFraction
  rw [show a+1+b=a+(b+1) by omega, ← sub_div, step_identity, abs_of_nonneg (by positivity)]
  apply (div_le_iff₀ (by positivity : 0 < (2:ℝ)^(a+(b+1)))).mpr
  calc
    _ ≤ ((2^a / Real.sqrt (m+1)) + (2^a / Real.sqrt (m+1))) *
        (2^b / Real.sqrt (m+1)) :=
      mul_le_mul (add_le_add (atomSum_bound _ _ ha _) (atomSum_bound _ _ ha _))
        (atomSum_bound _ _ hb _) hx (by positivity)
    _ = _ := by
      rw [pow_add, pow_succ]
      field_simp [hs.ne']
      nlinarith only [Real.sq_sqrt (by positivity : 0 ≤ (m : ℝ)+1)]

private theorem move_bound (m a b r : ℕ) (ha : 2*m ≤ a) (hb : 2*m ≤ b) :
    |jointFraction (a+r) b - jointFraction a (b+r)| ≤ r / (m+1 : ℝ) := by
  induction r generalizing b with
  | zero => simp
  | succ r ih =>
    calc
      _ ≤ |jointFraction ((a+r)+1) b - jointFraction (a+r) (b+1)| +
          |jointFraction (a+r) (b+1) - jointFraction a ((b+1)+r)| := by
        rw [show (b+1)+r=b+(r+1) by omega]
        exact abs_sub_le _ _ _
      _ ≤ 1/(m+1 : ℝ) + r/(m+1 : ℝ) :=
        add_le_add (step_bound m (a+r) b (by omega) hb) (ih (b+1) (by omega))
      _ = _ := by push_cast; ring

private def axis (s t : ℤ) : ℝ := if s=0 ∨ t=0 then 1 else 0

private theorem blockSum_swap (a b : ℕ) (f : ℤ → ℤ → ℝ) :
    blockSum b a f = blockSum a b (fun s t ↦ f s (-t)) := by
  unfold blockSum
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  congr 1 <;> ring

private theorem blockSum_negate (a b : ℕ) (f : ℤ → ℤ → ℝ) :
    blockSum a b f = blockSum a b (fun s t ↦ f (-s) (-t)) := by
  let flip (d : ℕ) : Cube d ≃ Cube d := Equiv.piCongrRight fun _ : Fin d ↦ Equiv.boolNot
  have hf (d : ℕ) (x : Cube d) : weight (flip d x) = -weight x :=
    Critical.imbalance_flip _ _
  unfold blockSum
  rw [←(flip a).sum_comp (fun x : Cube a ↦ ∑ y : Cube b, f (weight x + weight y) (weight x-weight y))]
  apply sum_congr rfl
  intro x _
  rw [←(flip b).sum_comp (fun y : Cube b ↦ f (weight (flip a x)+weight y) (weight (flip a x)-weight y))]
  apply sum_congr rfl
  intro y _
  simp only [hf]
  congr 1 <;> ring

private theorem blockSum_add (a b : ℕ) (f g : ℤ → ℤ → ℝ) :
    blockSum a b f + blockSum a b g = blockSum a b (fun s t ↦ f s t + g s t) := by
  simp [blockSum, sum_add_distrib]

private theorem mirror_identity (a b : ℕ) :
    2*(blockSum a b negBoth + blockSum b a negBoth) + blockSum a b axis = 2^(a+b) := by
  rw [two_mul]
  conv_lhs =>
    arg 1; arg 1; arg 2
    rw [blockSum_swap]
  conv_lhs =>
    arg 1; arg 2; arg 1
    rw [blockSum_negate]
  conv_lhs =>
    arg 1; arg 2; arg 2
    rw [blockSum_swap, blockSum_negate]
  repeat rw [blockSum_add]
  have hyp (s t : ℤ) :
      (negBoth s t + negBoth s (-t)) + (negBoth (-s) (-t) + negBoth (-s) (-(-t))) +
        axis s t = 1 := by
    unfold negBoth axis
    split_ifs <;> norm_num <;> omega
  simp only [blockSum, hyp]
  simp [Cube, pow_add]

private theorem axis_bound (m a b : ℕ) (ha : 2*m ≤ a) :
    blockSum a b axis ≤ 2^(a+b) * (2 / Real.sqrt (m+1)) := by
  unfold blockSum
  rw [sum_comm]
  have hpoint (x y : ℤ) : axis (x+y) (x-y) ≤ atom x (-y) + atom x y := by
    unfold axis atom
    split_ifs <;> norm_num
    omega
  calc
    _ ≤ ∑ y : Cube b, (atomSum a (-weight y) + atomSum a (weight y)) := by
      apply sum_le_sum
      intro y _
      rw [atomSum, atomSum, ←sum_add_distrib]
      exact sum_le_sum (fun x _ ↦ hpoint _ _)
    _ ≤ ∑ _ : Cube b, (2^a / Real.sqrt (m+1) + 2^a / Real.sqrt (m+1)) :=
      sum_le_sum (fun y _ ↦ add_le_add (atomSum_bound _ _ ha _) (atomSum_bound _ _ ha _))
    _ = _ := by simp [Cube, pow_add]; ring

/-- A dimension-uniform quantitative estimate for two half-balls. -/
theorem jointFraction_quarter (a b m : ℕ) (ha : 2*m ≤ a) (hb : 2*m ≤ b) :
    |jointFraction a b - 1/4| ≤ |(a:ℝ)-b| / (2*(m+1)) + 1 / (2*Real.sqrt (m+1)) := by
  have hmove : |jointFraction a b - jointFraction b a| ≤ |(a:ℝ)-b| / (m+1) := by
    rcases le_total b a with h | h
    · have hh := move_bound m b b (a-b) hb hb
      rw [Nat.add_sub_of_le h, Nat.cast_sub h] at hh
      rwa [abs_of_nonneg (show 0 ≤ (a:ℝ)-b from sub_nonneg.mpr (by exact_mod_cast h))]
    · have hh := move_bound m a a (b-a) ha ha
      rw [Nat.add_sub_of_le h, Nat.cast_sub h] at hh
      rw [abs_sub_comm (jointFraction a b), abs_sub_comm (a:ℝ),
        abs_of_nonneg (show 0 ≤ (b:ℝ)-a from sub_nonneg.mpr (by exact_mod_cast h))]
      exact hh
  let M := (2:ℝ)^(a+b)
  have hM : 0 < M := by dsimp [M]; positivity
  have haxisP : 0 ≤ blockSum a b axis / M := by unfold blockSum axis; positivity
  have haxisU : blockSum a b axis / M ≤ 2 / Real.sqrt (m+1) := by
    apply (div_le_iff₀ hM).mpr
    simpa [M, mul_comm] using axis_bound m a b ha
  have hsum : 2*(jointFraction a b + jointFraction b a) + blockSum a b axis / M = 1 := by
    have h := mirror_identity a b
    unfold jointFraction
    rw [Nat.add_comm b a]
    change 2*(_/M + _/M) + _/M = 1
    field_simp
    dsimp [M]
    linarith
  rw [abs_le] at hmove ⊢
  have A : |(a:ℝ)-b| / (2*(m+1)) = (|(a:ℝ)-b| / (m+1))/2 := by rw [mul_comm (2:ℝ), div_mul_eq_div_div]
  have B : 1 / (2*Real.sqrt (m+1)) = (2 / Real.sqrt (m+1))/4 := by ring
  rw [A,B]
  constructor <;> linarith [hmove.1, hmove.2]

private def inside {d : ℕ} (u z : Cube d) : Prop := Critical.imbalance u z < 0

private theorem adj_iff {d : ℕ} (u z : Cube d) :
    Adj 1 (1/2) u z ↔ u ≠ z ∧ inside u z := by
  unfold Adj inside Critical.imbalance
  rw [Real.rpow_one, hammingDist_comm z u, hammingDist_pos]
  constructor
  · rintro ⟨hne,h⟩
    refine ⟨hne, ?_⟩
    have h' : 2*(hammingDist u z : ℝ) < d := by linarith
    exact sub_neg.mpr (by exact_mod_cast h')
  · rintro ⟨hne,h⟩
    refine ⟨hne, ?_⟩
    have h' : 2*(hammingDist u z : ℝ) < d := by exact_mod_cast sub_neg.mp h
    linarith

/-- The actual neighbor set uses the source's strict cutoff and excludes the center. -/
noncomputable def neighbors {d : ℕ} (u : Cube d) : Finset (Cube d) :=
  univ.filter (Adj 1 (1/2) u)

/-- Degree and codegree fractions below use the full cube cardinality as
denominator, so conditioning away the prescribed endpoints is explicit. -/
noncomputable def codegreeFraction {d : ℕ} (u v : Cube d) : ℝ :=
  ((neighbors u ∩ neighbors v).card : ℝ) / 2^d

theorem codegree_quarter {d : ℕ} (u v : Cube d) (m : ℕ)
    (ha : 2*m ≤ d - hammingDist u v) (hb : 2*m ≤ hammingDist u v) :
    |codegreeFraction u v - 1/4| ≤
      |(d : ℝ) - 2*hammingDist u v| / (2*(m+1)) + 1/(2*Real.sqrt (m+1)) + 2/(2:ℝ)^d := by
  classical
  let a := d-hammingDist u v
  let b := hammingDist u v
  let R := univ.filter (fun z : Cube d ↦ inside u z ∧ inside v z)
  let E := neighbors u ∩ neighbors v
  have hle : hammingDist u v ≤ d := by simpa using hammingDist_le_card_fintype (x := u) (y := v)
  have hab : a+b=d := Nat.sub_add_cancel hle
  have heq : (R.card : ℝ) / 2^d = jointFraction a b := by
    unfold jointFraction
    rw [hab]
    congr 1
    rw [←two_center_sum u v]
    rw [show (R.card : ℝ) = ∑ z : Cube d, if inside u z ∧ inside v z then 1 else 0 from
      Finset.natCast_card_filter (R:=ℝ) (fun z : Cube d ↦ inside u z ∧ inside v z) univ]
    apply sum_congr rfl
    intro z _
    unfold inside negBoth
    split_ifs <;> rfl
  have hs : E ⊆ R := by
    intro z hz
    have hh := mem_inter.mp hz
    exact mem_filter.mpr ⟨mem_univ _, (adj_iff _ _).mp (mem_filter.mp hh.1).2 |>.2,
      (adj_iff _ _).mp (mem_filter.mp hh.2).2 |>.2⟩
  have hcap : R ⊆ E ∪ {u,v} := by
    intro z hz
    obtain ⟨_,hz₁,hz₂⟩ := mem_filter.mp hz
    by_cases hu : u=z
    · simp [←hu]
    by_cases hv : v=z
    · simp [←hv]
    exact mem_union_left _ (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (adj_iff _ _).mpr ⟨hu,hz₁⟩⟩,
      mem_filter.mpr ⟨mem_univ _, (adj_iff _ _).mpr ⟨hv,hz₂⟩⟩⟩)
  have htwo : R.card ≤ E.card + 2 := by
    have h := (card_le_card hcap).trans (card_union_le _ _)
    have hh : ({u,v} : Finset (Cube d)).card ≤ 2 := by
      by_cases h : u=v <;> simp [h]
    omega
  have err : |codegreeFraction u v - jointFraction a b| ≤ 2/(2:ℝ)^d := by
    rw [←heq]
    change |(E.card : ℝ)/2^d - (R.card : ℝ)/2^d| ≤ _
    rw [←sub_div, abs_div, abs_of_pos (by positivity : 0 < (2:ℝ)^d)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [abs_le]
    have h₁ : (R.card : ℝ) ≤ E.card + 2 := by exact_mod_cast htwo
    have h₂ : (E.card : ℝ) ≤ R.card := by exact_mod_cast card_le_card hs
    constructor <;> linarith
  have D : (a : ℝ)-b = (d:ℝ)-2*hammingDist u v := by dsimp [a,b]; rw [Nat.cast_sub hle]; ring
  have hq := jointFraction_quarter a b m ha hb
  rw [D] at hq
  have hh := abs_sub_le (codegreeFraction u v) (jointFraction a b) (1/4)
  linarith

noncomputable def degreeFraction {d : ℕ} (u : Cube d) : ℝ :=
  ((neighbors u).card : ℝ) / 2^d

/-- A half-ball has exactly half of the non-tie mass. Removing its center
changes its density by at most one cube atom. -/
theorem degree_half {d : ℕ} (u : Cube d) (m : ℕ) (hm : 2*m ≤ d) :
    |degreeFraction u - 1/2| ≤ 1/(2*Real.sqrt (m+1)) + 1/(2:ℝ)^d := by
  classical
  let R := univ.filter (inside u)
  let T := univ.filter (fun z : Cube d ↦ Critical.imbalance u z = 0)
  let flip : Cube d ≃ Cube d := Equiv.piCongrRight fun _ : Fin d ↦ Equiv.boolNot
  let I (x : ℤ) : ℝ := if x < 0 then 1 else 0
  have hr : (R.card : ℝ) = ∑ z : Cube d, I (Critical.imbalance u z) := by
    rw [show (R.card : ℝ) = ∑ z : Cube d, if inside u z then 1 else 0 from
      natCast_card_filter (R:=ℝ) (inside u) univ]
    apply sum_congr rfl
    intro z _
    unfold inside I
    split_ifs <;> rfl
  have ht : (T.card : ℝ) = ∑ z : Cube d, atom (Critical.imbalance u z) 0 := by
    rw [show (T.card : ℝ) = ∑ z : Cube d, if Critical.imbalance u z = 0 then 1 else 0 from
      natCast_card_filter (R:=ℝ) _ univ]
    apply sum_congr rfl
    intro z _
    unfold atom
    split_ifs <;> rfl
  have hf (z : Cube d) : Critical.imbalance u (flip z) = -Critical.imbalance u z :=
    Critical.imbalance_flip _ _
  have hsum : 2*(R.card : ℝ) + T.card = 2^d := by
    rw [hr, ht, two_mul]
    conv_lhs =>
      arg 1; arg 2
      rw [←flip.sum_comp (fun z ↦ I (Critical.imbalance u z))]
    simp only [hf, ←sum_add_distrib]
    have point (x : ℤ) : I x + I (-x) + atom x 0 = 1 := by
      unfold I atom
      split_ifs <;> norm_num <;> omega
    simp [point, Cube]
  have hT : (T.card : ℝ) ≤ (2:ℝ)^d / Real.sqrt (m+1) := by
    let r := d/2
    have hs : T ⊆ univ.filter (fun z ↦ hammingDist z u = r) := by
      intro z hz
      have h : 2*(hammingDist z u : ℤ) - d = 0 := (mem_filter.mp hz).2
      apply mem_filter.mpr
      exact ⟨mem_univ _, by dsimp [r]; omega⟩
    have hcard := Critical.count_hamming_shell d r u
    rw [Critical.count_eq_filter_card] at hcard
    exact le_trans (by exact_mod_cast (card_le_card hs).trans_eq hcard) (choose_uniform m d hm r)
  have hsub : neighbors u ⊆ R := fun z hz ↦
    mem_filter.mpr ⟨mem_univ _, ((adj_iff u z).mp (mem_filter.mp hz).2).2⟩
  have hcover : R ⊆ insert u (neighbors u) := by
    intro z hz
    by_cases h : u=z
    · simp [←h]
    exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, (adj_iff u z).mpr ⟨h,(mem_filter.mp hz).2⟩⟩)
  have hR : (R.card : ℝ) ≤ (neighbors u).card + 1 := by
    exact_mod_cast (card_le_card hcover).trans (card_insert_le u (neighbors u))
  have hN : ((neighbors u).card : ℝ) ≤ R.card := by exact_mod_cast card_le_card hsub
  have hpow : 0 < (2:ℝ)^d := by positivity
  have hn := div_le_div_of_nonneg_right hN hpow.le
  have hrn := div_le_div_of_nonneg_right hR hpow.le
  rw [add_div] at hrn
  have htn : (T.card : ℝ) / 2^d ≤ 1 / Real.sqrt (m+1) := by
    apply (div_le_iff₀ hpow).mpr
    simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using hT
  have hsumn : 2*((R.card : ℝ) / 2^d) + T.card / 2^d = 1 := by
    field_simp
    linarith
  have hn₀ : 0 ≤ (T.card : ℝ) / 2^d := by positivity
  have hinv : 1/(2*Real.sqrt (m+1)) = (1/Real.sqrt (m+1))/2 := by ring
  unfold degreeFraction
  rw [hinv, abs_le]
  constructor <;> linarith [show 0 ≤ 1/(2:ℝ)^d by positivity]

/-- Uniform population degree, without prescribing a second endpoint. -/
theorem critical_degree_bound {d : ℕ} (hd : 8000000 ≤ d) (u : Cube d) :
    |degreeFraction u - 1/2| ≤ 1/500 := by
  let m := d/8
  have hm : 1000000 ≤ m := by dsimp [m]; omega
  have hmR : (1000000:ℝ) ≤ m := by exact_mod_cast hm
  have hsqrt : (1000:ℝ) ≤ Real.sqrt (m+1) := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  have hpow : (8000000:ℝ) ≤ (2:ℝ)^d := by exact_mod_cast hd.trans (Nat.lt_two_pow_self.le)
  have hrow : 1/(2*Real.sqrt (m+1)) ≤ (1:ℝ)/2000 :=
    (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
  have hdel : 1/(2:ℝ)^d ≤ (1:ℝ)/8000 :=
    (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
  linarith [degree_half u m (by dsimp [m]; omega)]

/-- Concrete uniform population bounds with slack for sampling. The
numerical dimension is immaterial for the asymptotic statement. -/
theorem critical_population_bounds {d : ℕ} (hd : 8000000 ≤ d) (u v : Cube d)
    (hbalanced : |(d:ℝ)-2*hammingDist u v| ≤ d/4000) :
    |degreeFraction u - 1/2| ≤ 1/500 ∧ |codegreeFraction u v - 1/4| ≤ 1/500 := by
  let m := d/8
  have hm : 1000000 ≤ m := by dsimp [m]; omega
  have hdR : (8000000:ℝ) ≤ d := by exact_mod_cast hd
  have hmR : (1000000:ℝ) ≤ m := by exact_mod_cast hm
  have hsmall : (d:ℝ) < 8*((m:ℝ)+1) := by
    have h : d < 8*(m+1) := by dsimp [m]; omega
    exact_mod_cast h
  have hle : hammingDist u v ≤ d := by simpa using hammingDist_le_card_fintype (x:=u) (y:=v)
  have hb : 2*m ≤ hammingDist u v := by
    have hm' : 8 * m ≤ d := by dsimp [m]; omega
    have hr : (8:ℝ)*m ≤ d := by exact_mod_cast hm'
    exact_mod_cast (show (2:ℝ)*m ≤ hammingDist u v by linarith [(abs_le.mp hbalanced).2])
  have ha : 2*m ≤ d-hammingDist u v := by
    have hm' : 8 * m ≤ d := by dsimp [m]; omega
    have hr : (8:ℝ)*m ≤ d := by exact_mod_cast hm'
    have h : (2:ℝ)*m + hammingDist u v ≤ d := by linarith [(abs_le.mp hbalanced).1]
    have : 2*m + hammingDist u v ≤ d := by exact_mod_cast h
    omega
  have hsqrt : (1000:ℝ) ≤ Real.sqrt (m+1) := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  have hpow : (8000000:ℝ) ≤ (2:ℝ)^d := by
    exact_mod_cast hd.trans (Nat.lt_two_pow_self.le)
  have hrow : 1/(2*Real.sqrt (m+1)) ≤ (1:ℝ)/2000 :=
    (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
  have hdel : 2/(2:ℝ)^d ≤ (1:ℝ)/8000 :=
    (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
  have hh : |(d:ℝ)-2*hammingDist u v| / (2*(m+1)) ≤ (1:ℝ)/1000 :=
    (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
  constructor
  · exact critical_degree_bound hd u
  · linarith [codegree_quarter u v m ha hb]

/-- Eligibility for the simultaneous codegree sample estimate. -/
def balanced {d : ℕ} (u v : Cube d) : Prop :=
  |(d : ℝ) - 2*hammingDist u v| ≤ d/4000

theorem balanced_symm {d : ℕ} (u v : Cube d) : balanced u v ↔ balanced v u := by
  unfold balanced
  rw [hammingDist_comm]

open Filter Topology in
/-- The probability that any two distinct vertices of the actual fixed-size
sample fail eligibility tends to zero when d/log n tends to infinity. -/
theorem sampled_pair_balance {d : ℕ → ℕ} (hd : growsFasterThanLog d) :
    Tendsto (fun n ↦ Sparse.pairProbability
      (fun u v : Cube (d n) ↦ ¬balanced u v) n) atTop (𝓝 0) := by
  classical
  let lo := (3999:ℝ)/8000
  let hi := (4001:ℝ)/8000
  have hlow := Sparse.lowerBandConcentration_of_growth hd lo (by norm_num [lo]) (by norm_num [lo])
  have hhigh := Sparse.upperBandConcentration_of_growth hd (β:=hi) (by norm_num [hi])
  have hboth := hlow.add hhigh
  simp only [add_zero] at hboth
  apply squeeze_zero' (Eventually.of_forall (fun n ↦ by unfold Sparse.pairProbability; positivity)) _ hboth
  apply Eventually.of_forall
  intro n
  let S := (univ : Finset (Cube (d n))).powersetCard n
  let W := S.filter (Sparse.hasPair (fun u v : Cube (d n) ↦ ¬balanced u v))
  let L := S.filter (Sparse.belowBand lo)
  let H := S.filter (Sparse.hasPair (fun u v : Cube (d n) ↦ hi*d n ≤ (hammingDist u v : ℝ)))
  have sub : W ⊆ L ∪ H := by
    intro s hs
    obtain ⟨hs, u, hu, v, hv, hne, he⟩ := mem_filter.mp hs
    change ¬|(d n : ℝ) - 2*hammingDist u v| ≤ d n/4000 at he
    rcases lt_abs.mp (lt_of_not_ge he) with hl | hh
    · apply mem_union_left
      exact mem_filter.mpr ⟨hs,u,hu,v,hv,hne,by dsimp [lo]; linarith⟩
    · apply mem_union_right
      exact mem_filter.mpr ⟨hs,u,hu,v,hv,hne,by dsimp [hi]; linarith⟩
  have h : W.card ≤ L.card + H.card := (card_le_card sub).trans (card_union_le _ _)
  change (W.card : ℝ) / S.card ≤ (L.card : ℝ)/S.card + (H.card : ℝ)/S.card
  rw [←add_div]
  apply div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

end OMA.S_mo_338603.Overlap
end

section
/-!
# Concentration in a uniform fixed-size sample

We double count marked subsets inside a sample.  The order of the
binomial moment can grow with the sample size, giving exponential tails.
-/

namespace OMA.S_mo_338603.Sampling

open Finset

variable {α : Type*} [DecidableEq α]

/-- The upper tail of the number of marked members in a uniform sample. -/
def upperTail (U M : Finset α) (s t : ℕ) : Finset (Finset α) :=
  (U.powersetCard s).filter fun x ↦ t ≤ (x ∩ M).card

/-- Every upper-tail sample contains at least `t.choose r` marked r-subsets.
Each given marked r-subset belongs to exactly `(U.card-r).choose (s-r)` samples. -/
theorem upperTail_count (U M : Finset α) (hMU : M ⊆ U) (s t r : ℕ) (hrs : r ≤ s) :
    (upperTail U M s t).card * t.choose r ≤
      M.card.choose r * (U.card - r).choose (s-r) := by
  let S := U.powersetCard s
  let A := M.powersetCard r
  have members (x : Finset α) :
      A.filter (· ⊆ x) = (x ∩ M).powersetCard r := by
    ext y
    simp only [A, mem_filter, mem_powersetCard, subset_inter_iff]
    tauto
  have hits (y : Finset α) (hy : y ∈ A) :
      (S.filter (y ⊆ ·)).card = (U.card-r).choose (s-r) := by
    obtain ⟨hym, hyr⟩ := mem_powersetCard.mp hy
    simpa [S, hyr] using
      card_filter_powersetCard_subset y U s (hym.trans hMU) (hyr ▸ hrs)
  calc
    _ = ∑ _x ∈ upperTail U M s t, t.choose r := by simp
    _ ≤ ∑ x ∈ upperTail U M s t, (A.filter (· ⊆ x)).card := by
      apply sum_le_sum
      intro x hx
      rw [members, card_powersetCard]
      exact Nat.choose_le_choose r (mem_filter.mp hx).2
    _ ≤ ∑ x ∈ S, (A.filter (· ⊆ x)).card :=
      sum_le_sum_of_subset (filter_subset _ _)
    _ = ∑ y ∈ A, (S.filter (y ⊆ ·)).card := by
      calc
        _ = ∑ x ∈ S, ∑ y ∈ A, if y ⊆ x then 1 else 0 := by simp
        _ = ∑ y ∈ A, ∑ x ∈ S, if y ⊆ x then 1 else 0 := sum_comm
        _ = _ := by simp
    _ = _ := by
      rw [sum_congr rfl hits, sum_const, smul_eq_mul, show A.card = _ from card_powersetCard _ _]

/-- Sampling r times without replacement can only decrease the probability
that all draws belong to a marked subset. The denominators are cleared. -/
private theorem choose_ratio_pow (m N r : ℕ) (h : m ≤ N) :
    m.choose r * N^r ≤ N.choose r * m^r := by
  have aux : m.descFactorial r * N^r ≤ N.descFactorial r * m^r := by
    induction r with
    | zero => simp
    | succ r ih =>
      have step : (m-r)*N ≤ (N-r)*m := by
        by_cases hr : r ≤ m
        · have hN : r ≤ N := hr.trans h
          have h₁ := Nat.sub_add_cancel hr
          have h₂ := Nat.sub_add_cancel hN
          nlinarith [Nat.mul_le_mul_right r h]
        · simp [Nat.sub_eq_zero_of_le (by omega : m ≤ r)]
      simpa only [Nat.descFactorial_succ, pow_succ] using
        (show (m-r) * m.descFactorial r * (N^r * N) ≤
            (N-r) * N.descFactorial r * (m^r * m) from by
          calc
            _ = ((m-r)*N) * (m.descFactorial r * N^r) := by ring
            _ ≤ ((N-r)*m) * (N.descFactorial r * m^r) := Nat.mul_le_mul step ih
            _ = _ := by ring)
  simp only [Nat.descFactorial_eq_factorial_mul_choose, mul_assoc] at aux
  exact Nat.le_of_mul_le_mul_left aux (Nat.factorial_pos _)

private theorem choose_ratio_upper (s t r : ℕ) :
    s.choose r * (t+1-r)^r ≤ t.choose r * s^r := by
  have h := Nat.mul_le_mul (Nat.descFactorial_le_pow s r) (Nat.pow_sub_le_descFactorial t r)
  rw [Nat.mul_comm (s^r), Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_factorial_mul_choose] at h
  simp only [mul_assoc] at h
  exact Nat.le_of_mul_le_mul_left h (Nat.factorial_pos _)

/-- Exponential bound on the exact uniform-sample fraction. For an
upper-tail threshold a fixed fraction above the marked density, choose
`r` a sufficiently small positive fraction of `s` to have `ρ < 1`. -/
theorem upperTail_probability_le (U M : Finset α) (hMU : M ⊆ U)
    (s t r : ℕ) (hrs : r ≤ s) (hsU : s ≤ U.card) (hrt : r ≤ t)
    (hU : 0 < U.card) (ρ : ℝ) (_hρ : 0 ≤ ρ)
    (hbound : (s : ℝ) * M.card ≤ ρ * ((t+1-r : ℕ) : ℝ) * U.card) :
    ((upperTail U M s t).card : ℝ) / (U.powersetCard s).card ≤ ρ ^ r := by
  have h₁ := upperTail_count U M hMU s t r hrs
  have h₂ := choose_ratio_pow M.card U.card r (card_le_card hMU)
  have h₃ := choose_ratio_upper s t r
  have hid := Nat.choose_mul (n := U.card) hrs
  have hUchoose := Nat.choose_pos (hrs.trans hsU)
  have htail : (upperTail U M s t).card * t.choose r * U.card.choose r ≤
      U.card.choose s * s.choose r * M.card.choose r := by
    calc
      _ ≤ (M.card.choose r * (U.card-r).choose (s-r)) * U.card.choose r :=
        Nat.mul_le_mul_right _ h₁
      _ = (U.card.choose r * (U.card-r).choose (s-r)) * M.card.choose r := by ring
      _ = _ := by rw [← hid]
  have hcomb : (upperTail U M s t).card * ((t+1-r) * U.card)^r ≤
      U.card.choose s * (s * M.card)^r := by
    have hall := Nat.mul_le_mul (Nat.mul_le_mul htail (Nat.le_refl ((t+1-r)^r)))
      (Nat.le_refl (U.card^r))
    have rhs := Nat.mul_le_mul h₃ h₂
    apply Nat.le_of_mul_le_mul_left (c := t.choose r * U.card.choose r) _
      (Nat.mul_pos (Nat.choose_pos hrt) hUchoose)
    calc
      _ = (upperTail U M s t).card * t.choose r * U.card.choose r * (t+1-r)^r * U.card^r := by
        rw [mul_pow]; ring
      _ ≤ _ := hall
      _ = U.card.choose s * ((s.choose r * (t+1-r)^r) * (M.card.choose r * U.card^r)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ rhs
      _ = _ := by rw [mul_pow]; ring
  have hreal : ((upperTail U M s t).card : ℝ) * ((((t+1-r) * U.card : ℕ) : ℝ))^r ≤
      (U.card.choose s : ℝ) * ((s : ℝ) * M.card)^r := by exact_mod_cast hcomb
  have hpos : 0 < ((((t+1-r) * U.card : ℕ) : ℝ))^r := by
    have : 0 < t+1-r := by omega
    positivity
  rw [card_powersetCard, div_le_iff₀ (by exact_mod_cast Nat.choose_pos hsU)]
  apply (le_of_mul_le_mul_right _ hpos)
  calc
    _ ≤ _ := hreal
    _ ≤ (U.card.choose s : ℝ) * (ρ * ((t+1-r : ℕ) : ℝ) * U.card)^r := by gcongr
    _ = _ := by push_cast; simp only [mul_pow]; ring

/-- A density deviation of `δ` has an exponentially decreasing bound
even when sampling without replacement. -/
theorem upperDeviation_probability_le (U M : Finset α) (hMU : M ⊆ U)
    (s : ℕ) (hsU : s ≤ U.card) (hU : 0 < U.card)
    (p δ : ℝ) (hp : 0 ≤ p) (hp₁ : p ≤ 1) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hm : (M.card : ℝ) ≤ p * U.card) :
    ((upperTail U M s ⌈(p+δ)*s⌉₊).card : ℝ) / (U.powersetCard s).card ≤
      (1 + δ/2)⁻¹ ^ ⌊δ*s/2⌋₊ := by
  let r := ⌊δ*s/2⌋₊
  let t := ⌈(p+δ)*s⌉₊
  have hr : (r : ℝ) ≤ δ*s/2 := Nat.floor_le (by positivity)
  have ht : (p+δ)*s ≤ (t : ℝ) := Nat.le_ceil _
  have hrs : r ≤ s := by
    have : (r : ℝ) ≤ s := by nlinarith [mul_le_mul_of_nonneg_right hδ₁ (Nat.cast_nonneg s)]
    exact_mod_cast this
  have hrt : r ≤ t := by
    have : (r : ℝ) ≤ t := by nlinarith [mul_nonneg hp (Nat.cast_nonneg s), mul_nonneg hδ.le (Nat.cast_nonneg s)]
    exact_mod_cast this
  have hbase : (s : ℝ)*p*(1+δ/2) ≤ ((t+1-r : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg s) (sub_nonneg.mpr hp₁)) hδ.le]
  apply upperTail_probability_le U M hMU s t r hrs hsU hrt hU _ (by positivity)
  calc
    _ ≤ (s*p) * U.card := by simpa [mul_assoc] using mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg s)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg U.card)
      rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
      exact hbase

/-- Probability of a sample property in the uniform fixed-cardinality model. -/
noncomputable def sampleProbability (U : Finset α) (n : ℕ) (P : Finset α → Prop) : ℝ := by
  classical
  exact (((U.powersetCard n).filter P).card : ℝ) / (U.powersetCard n).card

def hasEndpointFailure (j : ℕ) (bad : Finset α → Finset α → Prop) (x : Finset α) : Prop :=
  ∃ e ∈ x.powersetCard j, bad e (x \ e)

open scoped Classical in
/-- Union bound over endpoint sets of size `j` inside the observed sample.
The mark event `bad e x` sees the prescribed endpoints `e` and the remaining
sample `x`. The factor is `n.choose j` even when the host is very large. -/
theorem endpoint_union_probability_le (U : Finset α) (n j : ℕ) (hjn : j ≤ n)
    (hnU : n ≤ U.card) (bad : Finset α → Finset α → Prop) (q : ℝ)
    (hbad : ∀ e ∈ U.powersetCard j, sampleProbability (U \ e) (n-j) (bad e) ≤ q) :
    sampleProbability U n (hasEndpointFailure j bad) ≤ n.choose j * q := by
  classical
  unfold sampleProbability at hbad ⊢
  let E := U.powersetCard j
  let B := fun e : Finset α ↦ ((U \ e).powersetCard (n-j)).filter (bad e)
  let W := (U.powersetCard n).filter (hasEndpointFailure j bad)
  have hcover : W ⊆ E.biUnion fun e ↦ (B e).image (· ∪ e) := by
    intro x hx
    obtain ⟨hxs, e, he, hx⟩ := mem_filter.mp hx
    obtain ⟨hxU, hxn⟩ := mem_powersetCard.mp hxs
    obtain ⟨hex, hej⟩ := mem_powersetCard.mp he
    have heU := hex.trans hxU
    refine mem_biUnion.mpr ⟨e, mem_powersetCard.mpr ⟨heU, hej⟩, ?_⟩
    refine mem_image.mpr ⟨x \ e, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, hx⟩, ?_⟩
    · intro z hz
      exact mem_sdiff.mpr ⟨hxU (mem_sdiff.mp hz).1, (mem_sdiff.mp hz).2⟩
    · rw [card_sdiff_of_subset hex, hxn, hej]
    · exact sdiff_union_of_subset hex
  have hsum : W.card ≤ ∑ e ∈ E, (B e).card :=
    ((card_le_card hcover).trans card_biUnion_le).trans
      (sum_le_sum fun _ _ ↦ card_image_le)
  let D := (U.card-j).choose (n-j)
  have hD : 0 < D := Nat.choose_pos (Nat.sub_le_sub_right hnU _)
  have hrow (e : Finset α) (he : e ∈ E) : ((B e).card : ℝ) ≤ q * D := by
    obtain ⟨heU, hej⟩ := mem_powersetCard.mp he
    have h := hbad e he
    rw [card_powersetCard, card_sdiff_of_subset heU, hej] at h
    exact (div_le_iff₀ (by exact_mod_cast hD)).mp h
  have hsumR : (W.card : ℝ) ≤ ∑ e ∈ E, ((B e).card : ℝ) := by exact_mod_cast hsum
  rw [card_powersetCard, div_le_iff₀ (by exact_mod_cast Nat.choose_pos hnU)]
  change (W.card : ℝ) ≤ _
  calc
    _ ≤ _ := hsumR
    _ ≤ ∑ _e ∈ E, q * (D : ℝ) := sum_le_sum hrow
    _ = q * (((U.card.choose j * D : ℕ) : ℝ)) := by simp [E]; ring
    _ = _ := by dsimp [D]; rw [← Nat.choose_mul hjn]; push_cast; ring

/-- A bad mark count for given population-density bounds, tolerance, and
number of free sampled vertices. -/
def outsideBand (M : Finset α) (s : ℕ) (lo hi δ : ℝ) (x : Finset α) : Prop :=
  ((x ∩ M).card : ℝ) ≤ (lo-δ)*s ∨ (hi+δ)*s ≤ ((x ∩ M).card : ℝ)

open scoped Classical in
/-- Two tails, using the complementary marks for the lower deviation. -/
theorem band_probability_le (U M : Finset α) (hMU : M ⊆ U)
    (s : ℕ) (hsU : s ≤ U.card) (hU : 0 < U.card)
    (lo hi δ : ℝ) (hlo : 0 ≤ lo) (hlo₁ : lo ≤ 1)
    (hhi : 0 ≤ hi) (hhi₁ : hi ≤ 1) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hml : lo * U.card ≤ (M.card : ℝ)) (hmu : (M.card : ℝ) ≤ hi * U.card) :
    sampleProbability U s (outsideBand M s lo hi δ) ≤ 2 * (1+δ/2)⁻¹ ^ ⌊δ*s/2⌋₊ := by
  classical
  let A := upperTail U M s ⌈(hi+δ)*s⌉₊
  let B := upperTail U (U \ M) s ⌈(1-lo+δ)*s⌉₊
  let W := (U.powersetCard s).filter (outsideBand M s lo hi δ)
  have hab : W ⊆ A ∪ B := by
    intro x hx
    obtain ⟨hxs, h⟩ := mem_filter.mp hx
    obtain ⟨hxU, hcard⟩ := mem_powersetCard.mp hxs
    rcases h with hlow | hhigh
    · have hcount := card_sdiff_add_card_inter x M
      rw [hcard] at hcount
      have heq : ((x \ M).card : ℝ) + ((x ∩ M).card : ℝ) = s := by exact_mod_cast hcount
      have hlarge : (1-lo+δ)*s ≤ ((x ∩ (U \ M)).card : ℝ) := by
        rw [← inter_sdiff_assoc, inter_eq_left.mpr hxU]
        linarith
      exact mem_union_right _ (mem_filter.mpr ⟨hxs, Nat.ceil_le.mpr hlarge⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hxs, Nat.ceil_le.mpr hhigh⟩)
  have hcomp : ((U \ M).card : ℝ) ≤ (1-lo)*U.card := by
    rw [card_sdiff_of_subset hMU, Nat.cast_sub (card_le_card hMU)]
    linarith
  have hA := upperDeviation_probability_le U M hMU s hsU hU hi δ hhi hhi₁ hδ hδ₁ hmu
  have hB := upperDeviation_probability_le U (U \ M) sdiff_subset s hsU hU (1-lo) δ
    (by linarith) (by linarith) hδ hδ₁ hcomp
  have hW : W.card ≤ A.card + B.card := (card_le_card hab).trans (card_union_le _ _)
  change (W.card : ℝ) / _ ≤ _
  calc
    _ ≤ ((A.card : ℝ)+B.card) / (U.powersetCard s).card := by gcongr; exact_mod_cast hW
    _ = (A.card : ℝ) / (U.powersetCard s).card + (B.card : ℝ) / (U.powersetCard s).card := add_div _ _ _
    _ ≤ _ := by dsimp [A, B]; linarith

open scoped Classical in
/-- Simultaneous fixed-size sampling concentration for endpoint-dependent
marked sets. Take `j = 1` for degrees and `j = 2` for codegrees. An eligibility
predicate permits restricting endpoint pairs to a separately proved distance band. -/
theorem endpoint_band_probability_le (U : Finset α) (n j : ℕ) (hjn : j ≤ n)
    (hnU : n ≤ U.card) (hjU : j < U.card)
    (mark : Finset α → Finset α) (eligible : Finset α → Prop)
    (lo hi δ : ℝ) (hlo : 0 ≤ lo) (hlo₁ : lo ≤ 1)
    (hhi : 0 ≤ hi) (hhi₁ : hi ≤ 1) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hmarks : ∀ e ∈ U.powersetCard j, eligible e →
      mark e ⊆ U \ e ∧ lo * (U \ e).card ≤ ((mark e).card : ℝ) ∧
      ((mark e).card : ℝ) ≤ hi * (U \ e).card) :
    sampleProbability U n (hasEndpointFailure j (fun e x ↦
      eligible e ∧ outsideBand (mark e) (n-j) lo hi δ x)) ≤
      n.choose j * (2 * (1+δ/2)⁻¹ ^ ⌊δ*((n-j : ℕ) : ℝ)/2⌋₊) := by
  classical
  refine endpoint_union_probability_le U n j hjn hnU
    (fun e x ↦ eligible e ∧ outsideBand (mark e) (n-j) lo hi δ x)
    (2 * (1+δ/2)⁻¹ ^ ⌊δ*((n-j : ℕ) : ℝ)/2⌋₊) ?_
  intro e he
  obtain ⟨heU, hej⟩ := mem_powersetCard.mp he
  by_cases hel : eligible e
  · obtain ⟨hMU, hml, hmu⟩ := hmarks e he hel
    have hsize : (U \ e).card = U.card-j := by rw [card_sdiff_of_subset heU, hej]
    simpa [hel] using band_probability_le (U \ e) (mark e) hMU (n-j)
      (by rw [hsize]; omega) (by rw [hsize]; omega) lo hi δ hlo hlo₁ hhi hhi₁ hδ hδ₁ hml hmu
  · simp [hel, sampleProbability]
    positivity

open Filter Topology in
/-- Any fixed number of endpoints is simultaneously covered with probability
tending to one. The estimate is uniform in the population and its marks. -/
theorem endpoint_error_tendsto_zero (j : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ (n.choose j : ℝ) *
      (2 * (1+δ/2)⁻¹ ^ ⌊δ*((n-j : ℕ) : ℝ)/2⌋₊)) atTop (𝓝 0) := by
  let ρ := (1+δ/2)⁻¹
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρ₁ : ρ < 1 := by dsimp [ρ]; rw [inv_lt_one₀ (by positivity)]; linarith
  let b := -(Real.log ρ) * δ/4
  have hb : 0 < b := div_pos (mul_pos (neg_pos.mpr (Real.log_neg hρ hρ₁)) hδ) (by norm_num)
  have hlim : Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ)^j * Real.exp (-b * n))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (j : ℝ) b hb).comp
      tendsto_natCast_atTop_atTop
    simpa only [Function.comp_apply, Real.rpow_natCast, mul_zero] using h.const_mul 2
  apply squeeze_zero' (Eventually.of_forall fun n ↦ by positivity) _ hlim
  filter_upwards [eventually_ge_atTop j,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop ((2*(j:ℝ)*δ+4)/δ)] with n hj hn
  have hn' := (div_le_iff₀ hδ).mp hn
  let k := ⌊δ*((n-j : ℕ) : ℝ)/2⌋₊
  have hfloor := Nat.lt_floor_add_one (δ*((n-j : ℕ) : ℝ)/2)
  change δ*((n-j : ℕ) : ℝ)/2 < (k : ℝ)+1 at hfloor
  rw [Nat.cast_sub hj] at hfloor
  have hk : δ*n/4 ≤ (k : ℝ) := by nlinarith
  have hpow : ρ^k ≤ Real.exp (-b * n) := by
    rw [← Real.exp_log hρ, ← Real.exp_nat_mul, Real.exp_le_exp]
    dsimp [b]
    nlinarith [mul_le_mul_of_nonpos_right hk (Real.log_neg hρ hρ₁).le]
  change (n.choose j : ℝ) * (2*ρ^k) ≤ _
  have hchoose : (n.choose j : ℝ) ≤ (n : ℝ)^j := by exact_mod_cast Nat.choose_le_pow n j
  calc
    _ ≤ (n : ℝ)^j * (2 * Real.exp (-b * n)) := by gcongr
    _ = _ := by ring

omit [DecidableEq α] in
/-- Monotonicity on the actual support of the uniform sample. -/
theorem sampleProbability_mono {U : Finset α} {n : ℕ} {P Q : Finset α → Prop}
    (h : ∀ x ∈ U.powersetCard n, P x → Q x) :
    sampleProbability U n P ≤ sampleProbability U n Q := by
  classical
  unfold sampleProbability
  have hsub : (U.powersetCard n).filter P ⊆ (U.powersetCard n).filter Q :=
    fun x hx ↦ mem_filter.mpr ⟨(mem_filter.mp hx).1, h x (mem_filter.mp hx).1 (mem_filter.mp hx).2⟩
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card hsub) (Nat.cast_nonneg _)

/-- A row in the sampled graph deviates by one percentage point from
`p*n`. This is measured using the full sampled set. -/
def rowFailure (M : Finset α) (n : ℕ) (p : ℝ) (x : Finset α) : Prop :=
  ((x ∩ M).card : ℝ) ≤ (p-1/100)*n ∨ (p+1/100)*n ≤ ((x ∩ M).card : ℝ)

/-- The explicit error budget for one- or two-vertex rows at tolerance 1/250. -/
noncomputable def rowError (n j : ℕ) : ℝ :=
  n.choose j * (2 * (1+(1/250 : ℝ)/2)⁻¹ ^ ⌊(1/250:ℝ)*((n-j : ℕ):ℝ)/2⌋₊)

open Filter Topology in
theorem rowError_tendsto_zero (j : ℕ) :
    Tendsto (fun n ↦ rowError n j) atTop (𝓝 0) :=
  endpoint_error_tendsto_zero j (1/250) (by norm_num)

private theorem full_row_probability_le (U : Finset α) (n j : ℕ) (hn : 2000 ≤ n)
    (hnU : n ≤ U.card) (hj : j ≤ 2) (p : ℝ) (hp₀ : 1/5 ≤ p) (hp₁ : p ≤ 4/5)
    (mark : Finset α → Finset α) (eligible : Finset α → Prop)
    (hmarks : ∀ e ∈ U.powersetCard j, eligible e →
      mark e ⊆ U \ e ∧ |((mark e).card : ℝ) / U.card - p| ≤ 1/500) :
    sampleProbability U n (fun x ↦ ∃ e ∈ x.powersetCard j,
      eligible e ∧ rowFailure (mark e) n p x) ≤ rowError n j := by
  classical
  let lo := p-3/1000
  let hi := p+3/1000
  let δ := (1/250 : ℝ)
  have hnj : j ≤ n := by omega
  have hjU : j < U.card := by omega
  have hUpos : 0 < (U.card : ℝ) := by exact_mod_cast (by omega : 0 < U.card)
  have hN : (2000:ℝ) ≤ U.card := by exact_mod_cast hn.trans hnU
  have hnR : (2000:ℝ) ≤ n := by exact_mod_cast hn
  have hjR : (j:ℝ) ≤ 2 := by exact_mod_cast hj
  have hrow (e : Finset α) (he : e ∈ U.powersetCard j) (hel : eligible e) :
      mark e ⊆ U \ e ∧ lo * (U \ e).card ≤ ((mark e).card : ℝ) ∧
        ((mark e).card : ℝ) ≤ hi * (U \ e).card := by
    obtain ⟨hsub, hraw⟩ := hmarks e he hel
    have h := abs_le.mp hraw
    have hlow : (p-1/500)*U.card ≤ ((mark e).card : ℝ) :=
      (le_div_iff₀ hUpos).mp (by linarith)
    have hhigh : ((mark e).card : ℝ) ≤ (p+1/500)*U.card :=
      (div_le_iff₀ hUpos).mp (by linarith)
    obtain ⟨heU, hej⟩ := mem_powersetCard.mp he
    rw [card_sdiff_of_subset heU, hej, Nat.cast_sub hjU.le]
    refine ⟨hsub, ?_, ?_⟩
    · dsimp [lo]
      nlinarith [mul_nonneg (show 0 ≤ p-3/1000 by linarith) (Nat.cast_nonneg j)]
    · dsimp [hi]
      have hpJ : (p+3/1000)*j ≤ 2 :=
        (mul_le_mul_of_nonneg_right (by linarith : p+3/1000 ≤ 1) (Nat.cast_nonneg j)).trans
          (by simpa using hjR)
      linarith
  apply le_trans (sampleProbability_mono (Q := hasEndpointFailure j
    (fun e x ↦ eligible e ∧ outsideBand (mark e) (n-j) lo hi δ x)) ?_)
  · exact endpoint_band_probability_le U n j hnj hnU hjU mark eligible lo hi δ
      (by dsimp [lo]; linarith) (by dsimp [lo]; linarith)
      (by dsimp [hi]; linarith) (by dsimp [hi]; linarith)
      (by norm_num [δ]) (by norm_num [δ]) hrow
  · rintro x hx ⟨e, he, hel, hb⟩
    obtain ⟨hex, hej⟩ := mem_powersetCard.mp he
    have heU := hex.trans (mem_powersetCard.mp hx).1
    obtain ⟨hmark, _⟩ := hmarks e (mem_powersetCard.mpr ⟨heU, hej⟩) hel
    have hinter : (x \ e) ∩ mark e = x ∩ mark e := by
      ext y
      simp only [mem_inter, mem_sdiff]
      exact ⟨fun h ↦ ⟨h.1.1,h.2⟩, fun h ↦ ⟨⟨h.1, (mem_sdiff.mp (hmark h.2)).2⟩, h.2⟩⟩
    refine ⟨e, he, hel, ?_⟩
    unfold outsideBand
    rw [hinter, Nat.cast_sub hnj]
    dsimp [lo, hi, δ]
    rcases hb with hlow | hhigh
    · left
      have hpJ : p*j ≤ 2 := (mul_le_mul_of_nonneg_right (by linarith : p ≤ 1)
        (Nat.cast_nonneg j)).trans (by simpa using hjR)
      nlinarith
    · right
      nlinarith [mul_nonneg (show 0 ≤ p+3/1000+1/250 by linarith) (Nat.cast_nonneg j)]

section GraphRows

variable [Fintype α]

/-- The host vertices adjacent to every specified endpoint. -/
private def common (N : α → Finset α) (e : Finset α) : Finset α :=
  univ.filter fun z ↦ ∀ u ∈ e, z ∈ N u

private theorem common_single (N : α → Finset α) (u : α) :
    common N {u} = N u := by ext z; simp [common]

private theorem common_pair (N : α → Finset α) (u v : α) :
    common N {u,v} = N u ∩ N v := by ext z; simp [common]

private theorem common_subset (N : α → Finset α) (hirr : ∀ u, u ∉ N u) (e : Finset α) :
    common N e ⊆ univ \ e := by
  intro z hz
  exact mem_sdiff.mpr ⟨mem_univ _, fun he ↦ hirr z ((mem_filter.mp hz).2 z he)⟩

/-- Simultaneous degree concentration. Every host row is allowed population
density between 0.498 and 0.502. -/
theorem degree_failure_probability_le (N : α → Finset α) (hirr : ∀ u, u ∉ N u)
    (n : ℕ) (hn : 2000 ≤ n) (hnU : n ≤ Fintype.card α)
    (hpop : ∀ u, |((N u).card : ℝ) / Fintype.card α - 1/2| ≤ 1/500) :
    sampleProbability univ n (fun x ↦ ∃ u ∈ x, rowFailure (N u) n (1/2) x) ≤
      rowError n 1 := by
  classical
  let eligible := fun _ : Finset α ↦ True
  have h := full_row_probability_le (univ : Finset α) n 1 hn (by simpa using hnU)
    (by decide) (1/2) (by norm_num) (by norm_num) (common N) eligible (by
      intro e he _
      obtain ⟨u, rfl⟩ := card_eq_one.mp (mem_powersetCard.mp he).2
      exact ⟨common_subset N hirr _, by simpa [common_single] using hpop u⟩)
  refine (sampleProbability_mono ?_).trans h
  rintro x _ ⟨u, hu, hb⟩
  exact ⟨{u}, mem_powersetCard.mpr ⟨singleton_subset_iff.mpr hu, card_singleton _⟩,
    True.intro, by simpa [common_single] using hb⟩

/-- Simultaneous codegree concentration for all eligible pairs in the
observed sample. Their full-population codegrees may differ by 0.002
from one quarter. The sample interval is 0.24n to 0.26n. -/
theorem codegree_failure_probability_le (N : α → Finset α) (hirr : ∀ u, u ∉ N u)
    (balanced : α → α → Prop) (n : ℕ) (hn : 2000 ≤ n) (hnU : n ≤ Fintype.card α)
    (hpop : ∀ u v, u ≠ v → balanced u v →
      |((N u ∩ N v).card : ℝ) / Fintype.card α - 1/4| ≤ 1/500) :
    sampleProbability univ n (fun x ↦ ∃ u ∈ x, ∃ v ∈ x, u ≠ v ∧ balanced u v ∧
      rowFailure (N u ∩ N v) n (1/4) x) ≤ rowError n 2 := by
  classical
  let eligible := fun e : Finset α ↦ ∃ u v, u ≠ v ∧ balanced u v ∧ e = {u,v}
  have h := full_row_probability_le (univ : Finset α) n 2 hn (by simpa using hnU)
    (by decide) (1/4) (by norm_num) (by norm_num) (common N) eligible (by
      rintro e _ ⟨u, v, huv, hb, rfl⟩
      exact ⟨common_subset N hirr _, by simpa [common_pair] using hpop u v huv hb⟩)
  refine (sampleProbability_mono ?_).trans h
  rintro x _ ⟨u, hu, v, hv, huv, hel, hb⟩
  exact ⟨{u,v}, mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨hu, singleton_subset_iff.mpr hv⟩,
    card_pair huv⟩, ⟨u,v,huv,hel,rfl⟩, by simpa [common_pair] using hb⟩

end GraphRows

omit [DecidableEq α] in
theorem sampleProbability_union_le (U : Finset α) (n : ℕ) (P Q : Finset α → Prop) :
    sampleProbability U n (fun x ↦ P x ∨ Q x) ≤
      sampleProbability U n P + sampleProbability U n Q := by
  classical
  let S := U.powersetCard n
  have heq : sampleProbability U n (fun x ↦ P x ∨ Q x) =
      (((S.filter P) ∪ (S.filter Q)).card : ℝ) / S.card := by
    unfold sampleProbability
    apply congrArg (fun t : Finset (Finset α) ↦ (t.card : ℝ) / S.card)
    ext x
    simp [S]
    tauto
  rw [heq]
  unfold sampleProbability
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_union_le (S.filter P) (S.filter Q))
    (Nat.cast_nonneg _)

/-- The degree and codegree conditions used by the graph argument. -/
def graphRowsGood (N : α → Finset α) (n : ℕ) (x : Finset α) : Prop :=
  (∀ u ∈ x, 49*(n:ℝ)/100 ≤ (x ∩ N u).card) ∧
  ∀ u ∈ x, ∀ v ∈ x, u ≠ v →
    24*(n:ℝ)/100 ≤ (x ∩ (N u ∩ N v)).card ∧
      ((x ∩ (N u ∩ N v)).card : ℝ) ≤ 26*n/100

/-- All sampled rows satisfy the graph argument's degree and codegree bounds,
apart from the balance exception and the two explicit sampling errors. -/
theorem graph_rows_failure_probability_le [Fintype α] (N : α → Finset α)
    (hirr : ∀ u, u ∉ N u) (balanced : α → α → Prop) (n : ℕ)
    (hn : 2000 ≤ n) (hnU : n ≤ Fintype.card α)
    (hdegree : ∀ u, |((N u).card : ℝ) / Fintype.card α - 1/2| ≤ 1/500)
    (hcodegree : ∀ u v, u ≠ v → balanced u v →
      |((N u ∩ N v).card : ℝ) / Fintype.card α - 1/4| ≤ 1/500) :
    sampleProbability univ n (fun x ↦ ¬ graphRowsGood N n x) ≤
      rowError n 1 + (rowError n 2 + sampleProbability univ n
        (fun x ↦ ∃ u ∈ x, ∃ v ∈ x, u ≠ v ∧ ¬ balanced u v)) := by
  classical
  let D := fun x : Finset α ↦ ∃ u ∈ x, rowFailure (N u) n (1/2) x
  let C := fun x : Finset α ↦ ∃ u ∈ x, ∃ v ∈ x, u ≠ v ∧ balanced u v ∧
    rowFailure (N u ∩ N v) n (1/4) x
  let H := fun x : Finset α ↦ ∃ u ∈ x, ∃ v ∈ x, u ≠ v ∧ ¬ balanced u v
  have cover (x : Finset α) (hx : ¬ graphRowsGood N n x) : D x ∨ C x ∨ H x := by
    by_contra h
    apply hx
    constructor
    · intro u hu
      by_contra! hf
      exact h (Or.inl ⟨u, hu, Or.inl (by linarith)⟩)
    · intro u hu v hv huv
      by_cases hb : balanced u v
      · constructor
        · by_contra! hf
          exact h (Or.inr (Or.inl ⟨u, hu, v, hv, huv, hb, Or.inl (by linarith)⟩))
        · by_contra! hf
          exact h (Or.inr (Or.inl ⟨u, hu, v, hv, huv, hb, Or.inr (by linarith)⟩))
      · exact False.elim (h (Or.inr (Or.inr ⟨u,hu,v,hv,huv,hb⟩)))
  calc
    _ ≤ sampleProbability univ n (fun x ↦ D x ∨ C x ∨ H x) :=
      sampleProbability_mono fun x _ ↦ cover x
    _ ≤ _ := sampleProbability_union_le univ n D (fun x ↦ C x ∨ H x)
    _ ≤ _ := add_le_add (degree_failure_probability_le N hirr n hn hnU hdegree)
      ((sampleProbability_union_le univ n C H).trans (add_le_add
        (codegree_failure_probability_le N hirr balanced n hn hnU hcodegree) le_rfl))

end OMA.S_mo_338603.Sampling
end

section
/-! # Simultaneous degree and codegree bounds for the sampled half-cube graph -/

namespace OMA.S_mo_338603.CriticalSample

open Filter Finset Overlap Sampling
open scoped Topology Classical

/-- The uniform numerical neighborhood bounds needed for Hamiltonicity.
The population size is n, and every count here is inside the sample. -/
def regular {d : ℕ} (n : ℕ) (s : Finset (Vertex d)) : Prop :=
  (∀ u ∈ s, (49:ℝ)/100*n ≤ ((s ∩ neighbors u).card : ℝ) ∧
    ((s ∩ neighbors u).card : ℝ) ≤ (51:ℝ)/100*n) ∧
  (∀ u ∈ s, ∀ v ∈ s, u ≠ v →
    (24:ℝ)/100*n ≤ ((s ∩ (neighbors u ∩ neighbors v)).card : ℝ) ∧
    ((s ∩ (neighbors u ∩ neighbors v)).card : ℝ) ≤ (26:ℝ)/100*n)

/-- An explicit finite upper bound on the failure probability. The
first term covers pairs whose ambient cube overlaps can be atypical.
The other two terms bound hypergeometric deviations of sampled rows. -/
theorem irregular_probability_le (d n : ℕ) (hd : 8000000 ≤ d)
    (hn : 2000 ≤ n) (hsize : n ≤ 2^d) :
    sampleProbability (univ : Finset (Vertex d)) n (fun s ↦ ¬regular n s) ≤
      Sparse.pairProbability (fun u v : Vertex d ↦ ¬balanced u v) n + rowError n 1 + rowError n 2 := by
  classical
  let U := (univ : Finset (Vertex d))
  let D := fun s : Finset (Vertex d) ↦ ∃ u ∈ s, rowFailure (neighbors u) n (1/2) s
  let C := fun s : Finset (Vertex d) ↦ ∃ u ∈ s, ∃ v ∈ s, u ≠ v ∧ balanced u v ∧
    rowFailure (neighbors u ∩ neighbors v) n (1/4) s
  let B := Sparse.hasPair (fun u v : Vertex d ↦ ¬balanced u v)
  have hirr (u : Vertex d) : u ∉ neighbors u := by simp [neighbors, Adj]
  have hN : Fintype.card (Vertex d) = 2^d := by simp [Vertex]
  have hdeg : sampleProbability U n D ≤ rowError n 1 :=
    degree_failure_probability_le neighbors hirr n hn (hN ▸ hsize) (fun u ↦ by
      simpa only [hN, Nat.cast_pow, Nat.cast_ofNat, degreeFraction] using critical_degree_bound hd u)
  have hcodeg : sampleProbability U n C ≤ rowError n 2 :=
    codegree_failure_probability_le neighbors hirr balanced n hn (hN ▸ hsize) (fun u v _ huv ↦ by
      simpa only [hN, Nat.cast_pow, Nat.cast_ofNat, codegreeFraction] using
        (critical_population_bounds hd u v huv).2)
  have hsub : sampleProbability U n (fun s ↦ ¬regular n s) ≤
      sampleProbability U n (fun s ↦ (B s ∨ D s) ∨ C s) := by
    apply sampleProbability_mono
    intro s _ hreg
    by_contra hnone
    push Not at hnone
    apply hreg
    constructor
    · intro u hu
      have hh : ¬rowFailure (neighbors u) n (1/2) s := fun h ↦ hnone.1.2 ⟨u,hu,h⟩
      unfold rowFailure at hh
      push Not at hh
      constructor <;> linarith [hh.1, hh.2]
    · intro u hu v hv hne
      have hel : balanced u v := by by_contra h; exact hnone.1.1 ⟨u,hu,v,hv,hne,h⟩
      have hh : ¬rowFailure (neighbors u ∩ neighbors v) n (1/4) s :=
        fun h ↦ hnone.2 ⟨u,hu,v,hv,hne,hel,h⟩
      unfold rowFailure at hh
      push Not at hh
      constructor <;> linarith [hh.1, hh.2]
  have h₁ := sampleProbability_union_le U n B D
  have h₂ := sampleProbability_union_le U n (fun s ↦ B s ∨ D s) C
  change sampleProbability U n _ ≤ sampleProbability U n B + _ + _
  linarith

/-- The fixed-size sample satisfies all the uniform degree and codegree
bounds simultaneously with failure probability tending to zero. -/
theorem irregular_probability_tendsto_zero {d : ℕ → ℕ} (hd : growsFasterThanLog d) :
    Tendsto (fun n ↦ sampleProbability (univ : Finset (Vertex (d n))) n (fun s ↦ ¬regular n s))
      atTop (𝓝 0) := by
  have hlim := ((sampled_pair_balance hd).add (rowError_tendsto_zero 1)).add (rowError_tendsto_zero 2)
  simp only [add_zero] at hlim
  apply squeeze_zero' (Eventually.of_forall (fun n ↦ by unfold sampleProbability; positivity)) _ hlim
  filter_upwards [(Sparse.dimension_tendsto_atTop hd).eventually_ge_atTop 8000000,
    eventually_ge_atTop 2000, Sparse.eventually_sample_feasible hd] with n hdn hn hN
  exact irregular_probability_le (d n) n (by exact_mod_cast hdn) hn hN

/-- Uniform half-cube regularity in the exact sample space of the problem. -/
theorem regular_probability_tendsto_one {d : ℕ → ℕ} (hd : growsFasterThanLog d) :
    Tendsto (fun n ↦ sampleProbability (univ : Finset (Vertex (d n))) n (regular n)) atTop (𝓝 1) := by
  classical
  have hlim := (tendsto_const_nhds (x := (1:ℝ))).sub (irregular_probability_tendsto_zero hd)
  simp only [sub_zero] at hlim
  apply hlim.congr'
  filter_upwards [Sparse.eventually_sample_feasible hd] with n hn
  let S := (univ : Finset (Vertex (d n))).powersetCard n
  have hp : 0 < S.card := by simpa [S, Vertex] using Nat.choose_pos hn
  apply sub_eq_of_eq_add
  unfold sampleProbability
  rw [←add_div, eq_div_iff (by exact_mod_cast hp.ne' : (S.card:ℝ) ≠ 0), one_mul,
    ←Nat.cast_add, Nat.cast_inj]
  rw [←card_union_of_disjoint]
  · apply congrArg Finset.card
    ext s
    simp only [mem_union, mem_filter]
    tauto
  · apply disjoint_left.mpr
    intro s hs ht
    simp only [mem_filter] at hs ht
    exact ht.2 hs.2

/-- Entry point for the deterministic path-extension proof. A threshold
attained by every sufficiently large regular sample has limiting source
probability one. -/
theorem path_limit_of_regular {d t : ℕ → ℕ} (hd : growsFasterThanLog d)
    (hpaths : ∀ᶠ n in atTop, ∀ s : Finset (Vertex (d n)), s.card = n →
      regular n s → t n ≤ pathCount 1 (1/2) s) :
    Tendsto (fun n ↦ pathProbability 1 (1/2) (d n) n (t n)) atTop (𝓝 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (regular_probability_tendsto_one hd) tendsto_const_nhds
  · filter_upwards [hpaths] with n hn
    have bridge : pathProbability 1 (1/2) (d n) n (t n) =
        sampleProbability (univ : Finset (Vertex (d n))) n (fun s ↦ t n ≤ pathCount 1 (1/2) s) := by
      unfold pathProbability sampleProbability
      apply congrArg (fun A : Finset (Finset (Vertex (d n))) ↦
        (A.card : ℝ) / ((univ : Finset (Vertex (d n))).powersetCard n).card)
      ext s
      simp only [mem_filter]
    rw [bridge]
    apply sampleProbability_mono
    intro s hs hreg
    exact hn s (mem_powersetCard.mp hs).2 hreg
  · exact Eventually.of_forall (fun n ↦ by
      unfold pathProbability
      exact div_le_one_of_le₀ (by exact_mod_cast card_filter_le _ _) (by positivity))

end OMA.S_mo_338603.CriticalSample
end

section
/-! Combine the strict phases with the exact two boundary limits. -/
namespace OMA.S_mo_338603

open Filter
open scoped Topology

theorem all_phases_of_critical
    (critical : ∀ d : ℕ → ℕ, growsFasterThanLog d →
      Tendsto (fun n ↦ pathProbability 1 (1/2) (d n) n 1) atTop (𝓝 1) ∧
      ∀ C : ℕ, 0 < C → Tendsto (fun n ↦ pathProbability 1 (1/2) (d n) n (n^C)) atTop (𝓝 1)) :
    type_of% @OMA.S_mo_338603.main := by
  intro d hd β hβ
  refine ⟨?_, Sparse.noInteriorThreshold_of_growth hd hβ.1⟩
  intro α hα
  by_cases ha : α = 1
  · subst α
    rcases lt_trichotomy β (1/2) with hb | hb | hb
    · simpa only [true_and, eq_self, if_neg (not_le.mpr hb)] using
        Sparse.subcritical_path_limits_of_growth hd hβ.1 (Or.inr ⟨rfl, hb⟩)
    · subst β
      simpa using critical d hd
    · simpa only [true_and, eq_self, if_pos (le_of_lt hb)] using
        Sparse.supercritical_path_limits_of_growth hd hb
  · have hlt : α < 1 := lt_of_le_of_ne hα.2 ha
    simpa [ha] using Sparse.subcritical_path_limits_of_growth hd hβ.1 (Or.inl hlt)

end OMA.S_mo_338603
end

section
namespace HammingDegreeBound

open Finset

/-- Row-overlap bound. For a graph, take the rows to be an independent set
and columns its complement, and use the zero-one adjacency matrix. -/
theorem overlap_bound {ι κ : Type*} [DecidableEq ι]
    (s : Finset ι) (t : Finset κ) (A : ι → κ → ℝ) (D U N : ℝ)
    (hD : 0 ≤ D) (hU : 0 ≤ U)
    (row : ∀ i ∈ s, D ≤ ∑ j ∈ t, A i j)
    (diag : ∀ i ∈ s, ∑ j ∈ t, A i j * A i j ≤ N)
    (pair : ∀ i ∈ s, ∀ k ∈ s, i ≠ k → ∑ j ∈ t, A i j * A k j ≤ U) :
    ((s.card : ℝ) * D)^2 ≤ (t.card : ℝ) * (s.card * N + s.card^2 * U) := by
  let col (j : κ) : ℝ := ∑ i ∈ s, A i j
  have first : (s.card : ℝ) * D ≤ ∑ j ∈ t, col j := by
    have h := Finset.sum_le_sum row
    calc
      (s.card : ℝ) * D = ∑ _i ∈ s, D := by simp
      _ ≤ ∑ i ∈ s, ∑ j ∈ t, A i j := h
      _ = _ := Finset.sum_comm
  have second : ∑ j ∈ t, col j ^ 2 ≤ s.card * N + s.card ^ 2 * U := by
    have exp (j : κ) : col j ^ 2 = ∑ i ∈ s, ∑ k ∈ s, A i j * A k j := by
      simp only [col, pow_two, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    simp_rw [exp]
    rw [Finset.sum_comm]
    calc
      _ = ∑ i ∈ s, ∑ k ∈ s, ∑ j ∈ t, A i j * A k j :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ ≤ ∑ i ∈ s, ∑ k ∈ s, ((if k = i then N else 0) + U) := by
        apply Finset.sum_le_sum
        intro i hi
        apply Finset.sum_le_sum
        intro k hk
        by_cases h : k = i
        · subst k
          simpa using (le_trans (diag i hi) (le_add_of_nonneg_right hU))
        · simpa [h] using pair i hi k hk (Ne.symm h)
      _ = _ := by
        simp [Finset.sum_add_distrib]
        ring
  calc
    ((s.card : ℝ) * D)^2 ≤ (∑ j ∈ t, col j)^2 :=
      pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hD) first 2
    _ ≤ (t.card : ℝ) * ∑ j ∈ t, col j^2 := sq_sum_le_card_mul_sum_sq
    _ ≤ _ := mul_le_mul_of_nonneg_left second (Nat.cast_nonneg _)

/-- Sufficient explicit tolerances at the critical radius. The intersection
bound allows codegrees up to 26 percent of the order of the graph. -/
theorem small_independent_class (n s : ℝ) (hn : 10000 ≤ n) (hs : 0 ≤ s)
    (bound : (s * (49*n/100))^2 ≤ (n-s) * (s*n+s^2*(26*n/100))) :
    s < n / 10 := by
  by_contra! large
  have npos : 0 < n := by linarith
  have smin : 1000 ≤ s := by linarith
  have spos : 0 < s := by linarith
  have hsmall : s*n ≤ s^2*n/1000 := by
    have h1 : 1000*s ≤ s*s := mul_le_mul_of_nonneg_right smin hs
    nlinarith [mul_le_mul_of_nonneg_right h1 npos.le]
  have htoo : (s * (49*n/100))^2 ≤ (9*n/10) * (s^2*n/1000+s^2*(26*n/100)) := by
    apply bound.trans
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have impossible : (s * (49*n/100))^2 - (9*n/10) * (s^2*n/1000+s^2*(26*n/100))
      = (13/2500 : ℝ) * (s*n)^2 := by ring
  have hp : 0 < (13/2500 : ℝ) * (s*n)^2 := by positivity
  linarith

/-- Concrete independent-set bound for a finite graph described by its neighbor sets. -/
theorem independent_set_bound {V : Type*} [Fintype V] [DecidableEq V]
    (N : V → Finset V) (s : Finset V)
    (hn : 10000 ≤ (Fintype.card V : ℝ))
    (indep : ∀ i ∈ s, Disjoint (N i) s)
    (degree : ∀ i ∈ s, 49 * (Fintype.card V : ℝ) / 100 ≤ (N i).card)
    (overlap : ∀ i ∈ s, ∀ k ∈ s, i ≠ k →
      (((N i) ∩ (N k)).card : ℝ) ≤ 26 * (Fintype.card V : ℝ) / 100) :
    (s.card : ℝ) < (Fintype.card V : ℝ) / 10 := by
  classical
  let A (i j : V) : ℝ := if j ∈ N i then 1 else 0
  have neighbors (i : V) (hi : i ∈ s) :
      sᶜ.filter (fun j => j ∈ N i) = N i := by
    ext j
    simpa using (and_iff_right_of_imp (fun (hj : j ∈ N i) =>
      (Finset.disjoint_left.mp (indep i hi) hj)))
  have row (i : V) (hi : i ∈ s) : ∑ j ∈ sᶜ, A i j = ((N i).card : ℝ) := by
    simp only [A, Finset.sum_boole, neighbors i hi]
  have diag (i : V) (hi : i ∈ s) :
      ∑ j ∈ sᶜ, A i j * A i j ≤ (Fintype.card V : ℝ) := by
    calc
      _ = ∑ j ∈ sᶜ, A i j := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : j ∈ N i <;> simp [A, hj]
      _ = _ := row i hi
      _ ≤ _ := by exact_mod_cast Finset.card_le_univ (N i)
  have pair (i : V) (hi : i ∈ s) (k : V) (hk : k ∈ s) (hne : i ≠ k) :
      ∑ j ∈ sᶜ, A i j * A k j ≤ 26 * (Fintype.card V : ℝ) / 100 := by
    calc
      _ = ∑ j ∈ sᶜ, (if j ∈ N i ∩ N k then (1 : ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases ji : j ∈ N i <;> by_cases jk : j ∈ N k <;> simp [A, ji, jk]
      _ ≤ (((N i) ∩ N k).card : ℝ) := by
        rw [Finset.sum_boole]
        exact_mod_cast Finset.card_le_card (fun j hj => (Finset.mem_filter.mp hj).2)
      _ ≤ _ := overlap i hi k hk hne
  apply small_independent_class _ _ hn (Nat.cast_nonneg _)
  have h := overlap_bound s sᶜ A _ _ (Fintype.card V : ℝ) (by positivity) (by positivity)
    (fun i hi => (degree i hi).trans_eq (row i hi).symm) diag pair
  rw [Finset.card_compl, Nat.cast_sub (Finset.card_le_univ s)] at h
  exact h

/-- Dividing the number of oriented path prefixes by two still beats every
fixed polynomial. The hypotheses are eventually satisfied for each fixed C. -/
theorem prefix_count_superpolynomial (n C : ℕ) (hn : 36 ≤ n)
    (hlong : 2 * (C + 1) ≤ n / 16 - 1) :
    n ^ C ≤ (n / 3) ^ (n / 16 - 1) / 2 := by
  have hq : 12 ≤ n / 3 := by omega
  have hround : n ≤ 3 * (n / 3) + 2 := by omega
  have hsq : n ≤ (n / 3) ^ 2 := by
    nlinarith [Nat.mul_le_mul_right (n / 3) hq]
  have hs : n ^ (C + 1) ≤ (n / 3) ^ (2 * (C + 1)) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left hsq _
  have hpow : (n / 3) ^ (2 * (C + 1)) ≤ (n / 3) ^ (n / 16 - 1) :=
    Nat.pow_le_pow_right (by omega) hlong
  have htwo : n ^ C * 2 ≤ n ^ (C + 1) := by
    rw [pow_succ]
    exact Nat.mul_le_mul_left _ (by omega)
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2 (htwo.trans (hs.trans hpow))

end HammingDegreeBound
end

section
namespace HammingHamilton

def IsCycle {V : Type*} (G : SimpleGraph V) (l : List V) : Prop :=
  l.Nodup ∧ 3 ≤ l.length ∧ l.IsChain G.Adj ∧
    ∀ a b, l.getLast? = some a → l.head? = some b → G.Adj a b

end HammingHamilton
end

section
namespace HammingHamilton

abbrev SpliceCycle {V : Type*} (G : SimpleGraph V) (l : List V) : Prop :=
  l.Nodup ∧ 3 ≤ l.length ∧ l.IsChain G.Adj ∧
    ∀ a b, l.getLast? = some a → l.head? = some b → G.Adj a b

theorem cycle_splice {V : Type*} (G : SimpleGraph V)
    (p q r : List V) (x x' y y' b : V)
    (hC : SpliceCycle G ((p ++ [x]) ++ (x' :: q ++ [y]) ++ (y' :: r)))
    (hb : b ∉ ((p ++ [x]) ++ (x' :: q ++ [y]) ++ (y' :: r)))
    (hxb : G.Adj x b) (hby : G.Adj b y) (hxy : G.Adj x' y') :
    SpliceCycle G ((p ++ [x]) ++ [b] ++ (x' :: q ++ [y]).reverse ++ (y' :: r)) := by
  let A := p ++ [x]
  let B := x' :: q ++ [y]
  let C := y' :: r
  change SpliceCycle G (A ++ B ++ C) at hC
  change b ∉ A ++ B ++ C at hb
  change SpliceCycle G (A ++ [b] ++ B.reverse ++ C)
  obtain ⟨hn, hlen, hchain, hclose⟩ := hC
  have ha : A ≠ [] := by simp [A]
  have hAlast : A.getLast? = some x := by simp [A]
  have hBhead : B.head? = some x' := rfl
  have hBlast : B.getLast? = some y := by
    exact List.getLast?_append_cons (x' :: q) y []
  have hrevHead : B.reverse.head? = some y := by simpa using hBlast
  have hrevLast : B.reverse.getLast? = some x' := by simpa using hBhead
  have hrevNe : B.reverse ≠ [] := by
    intro h
    simp [h] at hrevHead
  have hperm :
      (A ++ [b] ++ B.reverse ++ C).Perm (b :: (A ++ B ++ C)) := by
    have hmid : (A ++ b :: (B.reverse ++ C)).Perm (b :: (A ++ (B.reverse ++ C))) :=
      List.perm_middle
    have hrev : (b :: (A ++ B.reverse ++ C)).Perm (b :: (A ++ B ++ C)) :=
      (((List.reverse_perm B).append_left A).append_right C).cons b
    simpa [List.append_assoc] using hmid.trans (by simpa [List.append_assoc] using hrev)
  refine ⟨hperm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hb, hn⟩), ?_, ?_, ?_⟩
  · rw [hperm.length_eq]
    simp only [List.length_cons]
    omega
  · have hA := hchain.left_of_append.left_of_append
    have hB := hchain.left_of_append.right_of_append
    have hC := hchain.right_of_append
    have hBr : B.reverse.IsChain G.Adj :=
      List.isChain_reverse.mpr (hB.imp (fun _ _ h => G.adj_symm h))
    have hab : (A ++ [b]).IsChain G.Adj := hA.append (List.IsChain.singleton b) (by
      simpa [hAlast] using hxb)
    have habr : ((A ++ [b]) ++ B.reverse).IsChain G.Adj := hab.append hBr (by
      simpa [hrevHead] using hby)
    apply habr.append hC
    rw [List.getLast?_append_of_ne_nil _ hrevNe, hrevLast]
    simpa [C] using hxy
  · intro i j hi hj
    apply hclose i j
    · simpa only [List.getLast?_append_cons, C] using hi
    · simpa only [List.append_assoc, List.head?_append_of_ne_nil _ ha] using hj

theorem cycle_insert_one {V : Type*} (G : SimpleGraph V) (x z b : V) (r : List V)
    (h : IsCycle G (x :: z :: r)) (hb : b ∉ x :: z :: r)
    (hxb : G.Adj x b) (hbz : G.Adj b z) : IsCycle G (x :: b :: z :: r) := by
  obtain ⟨hn, hl, hc, hclose⟩ := h
  refine ⟨?_, ?_, List.isChain_cons_cons.mpr ⟨hxb,
    List.isChain_cons_cons.mpr ⟨hbz, hc.tail⟩⟩, ?_⟩
  · have hperm : (x :: b :: z :: r).Perm (b :: x :: z :: r) :=
      List.Perm.swap b x (z :: r)
    exact hperm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hb, hn⟩)
  · simp only [List.length_cons] at hl ⊢
    omega
  · intro i j hi hj
    apply hclose i j _ hj
    simpa only [List.getLast?_cons_cons] using hi

theorem cycle_insert_two {V : Type*} (G : SimpleGraph V) (x z b w : V) (r : List V)
    (h : IsCycle G (x :: z :: r)) (hb : b ∉ x :: z :: r)
    (hw : w ∉ x :: z :: r) (hbw : b ≠ w)
    (hxb : G.Adj x b) (hbwAdj : G.Adj b w) (hwz : G.Adj w z) :
    IsCycle G (x :: b :: w :: z :: r) := by
  obtain ⟨hn, hl, hc, hclose⟩ := h
  refine ⟨?_, ?_, List.isChain_cons_cons.mpr ⟨hxb, List.isChain_cons_cons.mpr
    ⟨hbwAdj, List.isChain_cons_cons.mpr ⟨hwz, hc.tail⟩⟩⟩, ?_⟩
  · have hperm : (x :: b :: w :: z :: r).Perm (b :: w :: x :: z :: r) :=
      (List.Perm.swap b x (w :: z :: r)).trans ((List.Perm.swap w x (z :: r)).cons b)
    exact hperm.nodup_iff.mpr (List.nodup_cons.mpr
      ⟨by simpa [hbw] using hb, List.nodup_cons.mpr ⟨hw, hn⟩⟩)
  · simp only [List.length_cons] at hl ⊢
    omega
  · intro i j hi hj
    apply hclose i j _ hj
    simpa only [List.getLast?_cons_cons] using hi

end HammingHamilton
end

section
namespace HammingHamilton

variable {V : Type*} {G : SimpleGraph V}

private theorem rotate_one {C : List V} (hC : IsCycle G C) : IsCycle G (C.rotate 1) := by
  obtain ⟨hn, hlen, path, close⟩ := hC
  refine ⟨(C.rotate_perm 1).nodup_iff.mpr hn, by simpa using hlen, ?_⟩
  cases C with
  | nil => simp at hlen
  | cons x t =>
    cases t with
    | nil => simp at hlen
    | cons y r =>
      rw [List.rotate_cons_succ, List.rotate_zero]
      constructor
      · apply path.tail.append (List.IsChain.singleton x)
        intro i hi j hj
        have hj' : j = x := by simpa using hj.symm
        subst j
        exact close i x (by
          simpa only [List.getLast?_cons_cons] using (show (y :: r).getLast? = some i from hi)) rfl
      · intro i j hi hj
        have hi' : x = i := by
          rw [List.getLast?_append_cons] at hi
          exact Option.some.inj hi
        have hj' : y = j := by simpa using hj
        simpa only [← hi', ← hj'] using path.rel

theorem IsCycle.rotate {C : List V} (hC : IsCycle G C) (n : ℕ) : IsCycle G (C.rotate n) := by
  induction n with
  | zero => simpa using hC
  | succ n ih => simpa only [List.rotate_rotate] using rotate_one ih

end HammingHamilton
end

section
namespace HammingHamilton

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {C : List V} {x y : V}

/-- Rotate a cyclic ordering to start with a specified outgoing edge. -/
private theorem rotation_at (hC : IsCycle G C) (hx : x ∈ C) :
    ∃ n r, C.rotate n = x :: C.formPerm x :: r := by
  obtain ⟨a, b, hab⟩ := List.append_of_mem hx
  have hrot : C.rotate a.length = x :: (b ++ a) := by
    rw [hab, List.rotate_append_length_eq]
    rfl
  have hπ := C.formPerm_rotate hC.1 a.length
  have hlen := (hC.rotate a.length).2.1
  have hnod := (hC.rotate a.length).1
  rw [hrot] at hπ hlen hnod
  cases htail : b ++ a with
  | nil => simp [htail] at hlen
  | cons z r =>
    rw [htail] at hπ hnod hrot
    have hz : C.formPerm x = z := by rw [← hπ]; exact List.formPerm_apply_head _ _ _ hnod
    exact ⟨a.length, r, hz ▸ hrot⟩

/-- A rotation placing one specified attachment and its successor first. -/
theorem position_one (hC : IsCycle G C) (hx : x ∈ C) :
    ∃ r, IsCycle G (x :: C.formPerm x :: r) ∧ C.Perm (x :: C.formPerm x :: r) := by
  obtain ⟨n, r, hrot⟩ := rotation_at hC hx
  exact ⟨r, hrot ▸ hC.rotate n, hrot ▸ (C.rotate_perm n).symm⟩

/-- A rotation placing both disjoint outgoing edges in their cyclic order. -/
theorem position_two (hC : IsCycle G C) (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y)
    (hnx : C.formPerm x ≠ y) (hny : C.formPerm y ≠ x) :
    ∃ q r, IsCycle G (([x] ++ (C.formPerm x :: q ++ [y])) ++ (C.formPerm y :: r)) ∧
      C.Perm (([x] ++ (C.formPerm x :: q ++ [y])) ++ (C.formPerm y :: r)) := by
  obtain ⟨n, t, hrot⟩ := rotation_at hC hx
  have hπ := C.formPerm_rotate hC.1 n
  have hyt := (C.rotate_perm n).mem_iff.mpr hy
  rw [hrot] at hyt hπ
  have hmem : y ∈ t := by simpa [Ne.symm hxy, Ne.symm hnx] using hyt
  obtain ⟨q, b, hqb⟩ := List.append_of_mem hmem
  rw [hqb] at hrot hπ
  cases b with
  | nil =>
    exfalso
    apply hny
    rw [← hπ]
    exact List.formPerm_cons_concat_apply_last x y (C.formPerm x :: q)
  | cons z r =>
    let a := x :: C.formPerm x :: q
    let w := a ++ (y :: z :: r)
    have hw : C.rotate n = w := hrot
    have hwr : w.rotate a.length = y :: z :: (r ++ a) := List.rotate_append_length_eq _ _
    have hN : w.Nodup := hw ▸ (hC.rotate n).1
    have hN' := (w.rotate_perm a.length).nodup_iff.mpr hN
    have hπ' := w.formPerm_rotate hN a.length
    rw [hwr] at hN' hπ'
    have hz : C.formPerm y = z := by
      rw [← (show w.formPerm = C.formPerm from hπ), ← hπ']
      exact List.formPerm_apply_head _ _ _ hN'
    have horder : C.rotate n =
        ([x] ++ (C.formPerm x :: q ++ [y])) ++ (C.formPerm y :: r) := by
      rw [hz, hrot]
      simp [List.append_assoc]
    exact ⟨q, r, horder ▸ hC.rotate n, horder ▸ (C.rotate_perm n).symm⟩

end HammingHamilton
end

section
namespace HammingHamilton

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem exists_common {m : ℕ} (hm : 0 < m)
    (hcommon : ∀ x y : V, x ≠ y → m ≤ ((G.neighborFinset x) ∩ (G.neighborFinset y)).card)
    {x y : V} (hxy : x ≠ y) : ∃ w, G.Adj x w ∧ G.Adj y w := by
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (hm.trans_le (hcommon x y hxy))
  simpa using (show ∃ w, w ∈ G.neighborFinset x ∧ w ∈ G.neighborFinset y from
    ⟨w, Finset.mem_inter.mp hw⟩)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem positive_threshold (m : ℕ) (z : V)
    (hind : ∀ S : Finset V, (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬G.Adj x y) → S.card ≤ m) :
    0 < m := by
  have h := hind {z} (by simp)
  rw [Finset.card_singleton] at h
  omega

private theorem initial_cycle (m : ℕ) (hsize : 2 ≤ Fintype.card V) (hm : 0 < m)
    (hcommon : ∀ x y : V, x ≠ y → m ≤ ((G.neighborFinset x) ∩ (G.neighborFinset y)).card) :
    ∃ C, IsCycle G C := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hsize
  obtain ⟨x, y, hxy⟩ := exists_pair_ne V
  obtain ⟨t, hxt, _⟩ := exists_common G hm hcommon hxy
  obtain ⟨u, hxu, htu⟩ := exists_common G hm hcommon hxt.ne
  refine ⟨[x, t, u], ?_, by simp, ?_, ?_⟩
  · simp [hxt.ne, hxu.ne, htu.ne]
  · simp [hxt, htu]
  · simpa using hxu.symm

omit [DecidableRel G.Adj] in
private theorem maximal_cycle (initial : ∃ C, IsCycle G C) :
    ∃ C, IsCycle G C ∧ ∀ L, IsCycle G L → L.length ≤ C.length := by
  classical
  let lengths := (Finset.range (Fintype.card V + 1)).filter (fun n => ∃ L, IsCycle G L ∧ L.length = n)
  have memlen {L : List V} (hL : IsCycle G L) : L.length ∈ lengths := by
    have h : L.length ≤ Fintype.card V := by
      rw [← List.toFinset_card_of_nodup hL.1]
      exact Finset.card_le_univ _
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), L, hL, rfl⟩
  obtain ⟨I, hI⟩ := initial
  have pos : lengths.Nonempty := ⟨I.length, memlen hI⟩
  obtain ⟨C, hC, hlen⟩ := (Finset.mem_filter.mp (Finset.max'_mem lengths pos)).2
  refine ⟨C, hC, fun L hL => ?_⟩
  rw [hlen]
  exact Finset.le_max' _ _ (memlen hL)

private theorem spanning_of_obstructions (m : ℕ) (hm : 0 < m)
    (hcommon : ∀ x y : V, x ≠ y → m ≤ ((G.neighborFinset x) ∩ (G.neighborFinset y)).card)
    (hind : ∀ S : Finset V, (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬G.Adj x y) → S.card ≤ m)
    (C : List V) (hC : IsCycle G C)
    (one : ∀ x ∈ C, ∀ b ∉ C, G.Adj b x → ¬G.Adj b (C.formPerm x))
    (two : ∀ x ∈ C, ∀ b ∉ C, ∀ w ∉ C, G.Adj b x → G.Adj b w → ¬G.Adj (C.formPerm x) w)
    (splice : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ∀ b ∉ C,
      G.Adj b x → G.Adj b y → ¬G.Adj (C.formPerm x) (C.formPerm y)) :
    C.toFinset = Finset.univ := by
  by_contra hnot
  obtain ⟨b₀, hb₀⟩ : ∃ b, b ∉ C := by
    by_contra! hh
    exact hnot (Finset.eq_univ_iff_forall.mpr (by simpa using hh))
  obtain ⟨v, hv⟩ : ∃ v, v ∈ C := by
    cases C with
    | nil => have := hC.2.1; simp at this
    | cons v r => exact ⟨v, List.mem_cons_self⟩
  obtain ⟨u, hbu, hvu⟩ := exists_common G hm hcommon (show b₀ ≠ v by rintro rfl; contradiction)
  obtain ⟨b, x, hb, hx, hbx⟩ : ∃ b x, b ∉ C ∧ x ∈ C ∧ G.Adj b x := by
    by_cases hu : u ∈ C
    · exact ⟨b₀, u, hb₀, hu, hbu⟩
    · exact ⟨u, v, hu, hv, hvu.symm⟩
  let T := C.toFinset.filter (fun y => G.Adj b y)
  let S := T.map C.formPerm.toEmbedding
  have hT {y} (hy : y ∈ T) : y ∈ C ∧ G.Adj b y := by simpa [T] using hy
  have next_in {y} (hy : y ∈ C) : C.formPerm y ∈ C := List.formPerm_apply_mem_of_mem hy
  have hbs : b ∉ S := by
    rintro h
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp h
    exact hb (next_in (hT hy).1)
  have bound : m ≤ T.card := by
    have hne : b ≠ C.formPerm x := fun e => hb (e ▸ next_in hx)
    apply (hcommon b (C.formPerm x) hne).trans (Finset.card_le_card ?_)
    intro w hw
    obtain ⟨hbw, hzw⟩ : G.Adj b w ∧ G.Adj (C.formPerm x) w := by simpa using hw
    have hwC : w ∈ C := by
      by_contra hw'
      exact two x hx b hb w hw' hbx hbw hzw
    simpa [T] using And.intro hwC hbw
  have first {y} (hy : y ∈ S) : ¬G.Adj b y := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hy
    exact one a (hT ha).1 b hb (hT ha).2
  have pair {y z} (hy : y ∈ S) (hz : z ∈ S) (hne : y ≠ z) : ¬G.Adj y z := by
    obtain ⟨c, hc, rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp hz
    apply splice c (hT hc).1 d (hT hd).1 (fun e => hne (congrArg _ e)) b hb (hT hc).2 (hT hd).2
  have impossible := hind (insert b S) (by
    intro y hy z hz hne h
    rcases Finset.mem_insert.mp hy with rfl | hy
    · rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hne rfl
      · exact first hz h
    · rcases Finset.mem_insert.mp hz with rfl | hz
      · exact first hy h.symm
      · exact pair hy hz hne h)
  rw [Finset.card_insert_of_notMem hbs, Finset.card_map] at impossible
  omega

private theorem spanning_of_positions (m : ℕ) (hm : 0 < m)
    (hcommon : ∀ x y : V, x ≠ y → m ≤ ((G.neighborFinset x) ∩ (G.neighborFinset y)).card)
    (hind : ∀ S : Finset V, (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬G.Adj x y) → S.card ≤ m)
    (C : List V) (hC : IsCycle G C)
    (maxC : ∀ L, IsCycle G L → L.length ≤ C.length)
    (position : ∀ x ∈ C, ∃ r : List V,
      IsCycle G (x :: C.formPerm x :: r) ∧ C.Perm (x :: C.formPerm x :: r))
    (positions : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → C.formPerm x ≠ y →
      C.formPerm y ≠ x → ∃ q r : List V,
      IsCycle G (([x] ++ (C.formPerm x :: q ++ [y])) ++ (C.formPerm y :: r)) ∧
      C.Perm (([x] ++ (C.formPerm x :: q ++ [y])) ++ (C.formPerm y :: r))) :
    C.toFinset = Finset.univ := by
  have one (x) (hx : x ∈ C) (b) (hb : b ∉ C) (hbx : G.Adj b x) : ¬G.Adj b (C.formPerm x) := by
    intro hs
    obtain ⟨r, hr, hp⟩ := position x hx
    have h := maxC _ (cycle_insert_one G x _ b r hr (fun e => hb (hp.mem_iff.mpr e)) hbx.symm hs)
    rw [hp.length_eq] at h
    simp at h
  apply spanning_of_obstructions G m hm hcommon hind C hC one
  · intro x hx b hb w hw hbx hbw hs
    obtain ⟨r, hr, hp⟩ := position x hx
    have h := maxC _ (cycle_insert_two G x _ b w r hr (fun e => hb (hp.mem_iff.mpr e))
      (fun e => hw (hp.mem_iff.mpr e)) hbw.ne hbx.symm hbw hs.symm)
    rw [hp.length_eq] at h
    simp only [List.length_cons] at h
    omega
  · intro x hx y hy hxy b hb hbx hby hs
    have hnx : C.formPerm x ≠ y := fun e => one x hx b hb hbx (e ▸ hby)
    have hny : C.formPerm y ≠ x := fun e => one y hy b hb hby (e ▸ hbx)
    obtain ⟨q, r, hr, hp⟩ := positions x hx y hy hxy hnx hny
    have h := maxC _ (cycle_splice G [] q r x _ y _ b hr (fun e => hb (hp.mem_iff.mpr e))
      hbx.symm hby hs)
    rw [hp.length_eq] at h
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_reverse] at h
    omega

omit [DecidableRel G.Adj] in
/-- Convert a cyclic ordering of all the vertices into Mathlib's Hamiltonian cycle. -/
theorem isHamiltonian_of_spanning_cycle (C : List V) (hC : IsCycle G C)
    (hspan : C.toFinset = Finset.univ) : G.IsHamiltonian := by
  have hne : C ≠ [] := by rintro rfl; have h := hC.2.1; simp at h
  let p := SimpleGraph.Walk.ofSupport C hne hC.2.2.1
  have hclose : G.Adj (C.getLast hne) (C.head hne) :=
    hC.2.2.2 _ _ (by simp [List.getLast?_eq_getLast_of_ne_nil hne])
      (by simp [List.head?_eq_some_head hne])
  let closed := SimpleGraph.Walk.cons hclose p
  have len : closed.length = C.length := by
    simp only [closed, p, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_ofSupport]
    have := hC.2.1
    omega
  have path : closed.tail.IsPath := by
    simpa [closed, p, SimpleGraph.Walk.isPath_def] using hC.1
  intro _
  refine ⟨_, closed, SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨?_, ?_⟩⟩
  · exact SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨path, len ▸ hC.2.1⟩
  · rw [len, ← List.toFinset_card_of_nodup hC.1, hspan, Finset.card_univ]

/-- A finite graph with a common-neighbor lower bound at least its independence number
has a cyclic ordering of all vertices, provided it has at least two vertices. -/
theorem spanning_cycle (m : ℕ) (hsize : 2 ≤ Fintype.card V)
    (hcommon : ∀ x y : V, x ≠ y → m ≤ ((G.neighborFinset x) ∩ (G.neighborFinset y)).card)
    (hind : ∀ S : Finset V, (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬G.Adj x y) → S.card ≤ m) :
    ∃ C, IsCycle G C ∧ C.toFinset = Finset.univ := by
  obtain ⟨z⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hm := positive_threshold G m z hind
  obtain ⟨C, hC, hmax⟩ := maximal_cycle G (initial_cycle G m hsize hm hcommon)
  refine ⟨C, hC, spanning_of_positions G m hm hcommon hind C hC hmax ?_ ?_⟩
  · intro x hx
    exact position_one hC hx
  · intro x hx y hy hxy hnx hny
    exact position_two hC hx hy hxy hnx hny

theorem hamiltonian_criterion (m : ℕ) (hsize : 2 ≤ Fintype.card V)
    (hcommon : ∀ x y : V, x ≠ y → m ≤ ((G.neighborFinset x) ∩ (G.neighborFinset y)).card)
    (hind : ∀ S : Finset V, (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬G.Adj x y) → S.card ≤ m) :
    G.IsHamiltonian := by
  obtain ⟨C, hC, hs⟩ := spanning_cycle G m hsize hcommon hind
  exact isHamiltonian_of_spanning_cycle G C hC hs

theorem anchored_traversal (m : ℕ) (hsize : 2 ≤ Fintype.card V)
    (hcommon : ∀ x y : V, x ≠ y → m ≤ ((G.neighborFinset x) ∩ (G.neighborFinset y)).card)
    (hind : ∀ S : Finset V, (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬G.Adj x y) → S.card ≤ m) (z : V) :
    ∃ q : List V, q.Nodup ∧ q.toFinset = Finset.univ ∧ q.head? = some z ∧ q.IsChain G.Adj := by
  obtain ⟨C, hC, hs⟩ := spanning_cycle G m hsize hcommon hind
  have hz : z ∈ C := List.mem_toFinset.mp (hs ▸ Finset.mem_univ z)
  obtain ⟨r, hr, hp⟩ := position_one hC hz
  refine ⟨_, hr.1, ?_, rfl, hr.2.2.1⟩
  apply Finset.eq_univ_iff_forall.mpr
  intro w
  exact List.mem_toFinset.mpr (hp.mem_iff.mp (List.mem_toFinset.mp (hs ▸ Finset.mem_univ w)))

end HammingHamilton
end

section
namespace OMA.S_mo_338603.PathExtensions

open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V]

/-- A residual spanning path may start at any chosen remaining vertex. -/
def ResidualTraversals (G : SimpleGraph V) (s : Finset V) (k : ℕ) : Prop :=
  ∀ D ⊆ s, D.card < k → ∀ z ∈ s \ D,
    ∃ q : List V, q.Nodup ∧ q.toFinset = s \ D ∧ q.head? = some z ∧ q.IsChain G.Adj

/-- Delete the prefix except its endpoint and splice in the anchored traversal. -/
theorem extend_prefix {G : SimpleGraph V} {s : Finset V} {k : ℕ}
    (residual : ResidualTraversals G s k) (p : List V) (hne : p ≠ [])
    (hlen : p.length ≤ k) (hnd : p.Nodup) (hs : p.toFinset ⊆ s)
    (hp : p.IsChain G.Adj) :
    ∃ w : List V, w.Nodup ∧ w.toFinset = s ∧ w.IsChain G.Adj ∧ p <+: w := by
  classical
  let l := p.dropLast
  let z := p.getLast hne
  have heq : l ++ [z] = p := List.dropLast_append_getLast hne
  rw [← heq] at hnd hs hp hlen
  have hl := (List.nodup_append'.mp hnd)
  have hzl : z ∉ l := fun h ↦ hl.2.2 h (by simp)
  have hls : l.toFinset ⊆ s := fun v hv ↦ hs (by simp [List.mem_toFinset.mp hv])
  have hzs : z ∈ s := hs (by simp)
  have hsmall : l.toFinset.card < k := by
    rw [List.toFinset_card_of_nodup hl.1]
    simpa using hlen
  obtain ⟨q,hq,hcover,hhead,hchain⟩ := residual l.toFinset hls hsmall z
    (Finset.mem_sdiff.mpr ⟨hzs, by simpa using hzl⟩)
  have hmem (v : V) : v ∈ q ↔ v ∈ s ∧ v ∉ l := by
    rw [← List.mem_toFinset, hcover]
    simp
  cases q with
  | nil => simp at hhead
  | cons a t =>
    have haz : a = z := by simpa using hhead
    subst a
    refine ⟨l ++ z :: t, ?_, ?_, ?_, ?_⟩
    · apply List.nodup_append'.mpr
      exact ⟨hl.1, hq, fun _ hlv hqv ↦ ((hmem _).mp hqv).2 hlv⟩
    · ext v
      simp only [List.mem_toFinset, List.mem_append, hmem]
      by_cases hv : v ∈ l
      · simp [hv, hls (List.mem_toFinset.mpr hv)]
      · simp [hv]
    · simpa using hp.append_overlap (l₃ := t) hchain (by simp)
    · exact ⟨t, by simp [← heq, List.append_assoc]⟩

/-- Branch on a fresh neighbor at the head. The family has a common final vertex. -/
theorem prefix_family {G : SimpleGraph V} {s : Finset V} {b k : ℕ}
    (z : V) (hz : z ∈ s)
    (branch : ∀ u ∈ s, b + k ≤ (s.filter (G.Adj u)).card)
    (j : ℕ) (hj : j < k) :
    ∃ f : (Fin j → Fin b) → List V, Function.Injective f ∧
      ∀ x, (f x).length = j + 1 ∧ (f x).Nodup ∧ (f x).toFinset ⊆ s ∧
        (f x).IsChain G.Adj := by
  classical
  induction j with
  | zero =>
    exact ⟨fun _ ↦ [z], fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ by simp [hz]⟩
  | succ j ih =>
    obtain ⟨f,hf,hgood⟩ := ih (by omega)
    have hne (x) : f x ≠ [] := by intro he; simpa [he] using (hgood x).1
    let head (x) := (f x).head (hne x)
    have hhead (x) : head x ∈ s := (hgood x).2.2.1 (List.mem_toFinset.mpr (List.head_mem _))
    let avail x := s.filter (G.Adj (head x)) \ (f x).toFinset
    have hsiz (x) : Fintype.card (Fin b) ≤ Fintype.card ↥(avail x) := by
      simp only [Fintype.card_fin, Fintype.card_coe]
      have h := Finset.card_le_card_sdiff_add_card (s := s.filter (G.Adj (head x))) (t := (f x).toFinset)
      have hlen : (f x).toFinset.card = j+1 := (List.toFinset_card_of_nodup (hgood x).2.1).trans (hgood x).1
      dsimp [avail]
      have hd := branch _ (hhead x)
      omega
    let E (x) := (Function.Embedding.nonempty_of_card_le (hsiz x)).some
    let g (y : Fin (j + 1) → Fin b) := (E (Fin.tail y) (y 0)).val :: f (Fin.tail y)
    refine ⟨g, ?_, ?_⟩
    · intro u v huv
      obtain ⟨htop, htail⟩ := List.cons.inj huv
      have hrest : Fin.tail u = Fin.tail v := hf htail
      change (E (Fin.tail u) (u 0)).val = (E (Fin.tail v) (v 0)).val at htop
      rw [hrest] at htop
      have h0 : u 0 = v 0 := (E _).injective (Subtype.ext htop)
      funext i
      exact Fin.cases h0 (fun i ↦ congrFun hrest i) i
    · intro y
      let x := Fin.tail y
      let v := (E x (y 0)).val
      have hv := Finset.mem_sdiff.mp (E x (y 0)).property
      obtain ⟨hvs, hadj⟩ := Finset.mem_filter.mp hv.1
      obtain ⟨hl, hnd, hsub, hc⟩ := hgood x
      change (v :: f x).length = _ ∧ (v :: f x).Nodup ∧ (v :: f x).toFinset ⊆ s ∧ _
      refine ⟨by simp [hl], List.nodup_cons.mpr ⟨fun h ↦ hv.2 (List.mem_toFinset.mpr h),hnd⟩,
        by simpa only [List.toFinset_cons] using Finset.insert_subset hvs hsub, hc.cons ?_⟩
      intro w hw
      have hw' : head x = w := by simpa [List.head?_eq_some_head (hne x), head] using hw
      exact hw' ▸ hadj.symm

/-- Turn a full traversal into the exact finite equivalence used by pathOrdering. -/
theorem ordering_of_list {s : Finset V} (w : List V) (hn : w.Nodup) (hs : w.toFinset = s) :
    ∃ e : Fin s.card ≃ ↥s, List.ofFn (fun i ↦ (e i).val) = w := by
  classical
  have hlen : w.length = s.card := by rw [← hs, List.toFinset_card_of_nodup hn]
  have hsub : w.toFinset ⊆ s := hs.le
  let e (i : Fin s.card) : ↥s :=
    ⟨w.get (Fin.cast hlen.symm i), hsub (List.mem_toFinset.mpr (List.get_mem ..))⟩
  have hinj : Function.Injective e := by
    intro i j hij
    exact (Fin.cast_injective _) (hn.get_inj_iff.mp (congrArg Subtype.val hij))
  have hsur : Function.Surjective e := by
    intro v
    have hmem : v.val ∈ w := List.mem_toFinset.mp (hs ▸ v.property)
    obtain ⟨i, hi⟩ := List.get_of_mem hmem
    exact ⟨i.cast hlen, Subtype.ext hi⟩
  refine ⟨Equiv.ofBijective e ⟨hinj, hsur⟩, ?_⟩
  exact (List.ofFn_congr (f := w.get) hlen).symm.trans (List.ofFn_get w)

/-- The Hamming relation as a simple graph on the full cube. -/
def cubeGraph {d : ℕ} (α β : ℝ) : SimpleGraph (Vertex d) where
  Adj := Adj α β
  symm := ⟨by intro u v huv; simpa only [Adj, hammingDist_comm v u] using huv⟩
  loopless := ⟨by intro v; simp [Adj]⟩

/-- Reversal preserves the required edge at each consecutive pair of positions. -/
theorem reverse_pathOrdering {d : ℕ} {α β : ℝ} {s : Finset (Vertex d)}
    {p : Fin s.card ≃ ↥s} (hp : pathOrdering α β s p) :
    pathOrdering α β s (Fin.revPerm.trans p) := by
  intro i hi
  let j := s.card - (i+2)
  have hj : j+1 < s.card := by dsimp [j]; omega
  have h0 : (⟨i, by omega⟩ : Fin s.card).rev = ⟨j+1,hj⟩ := by
    apply Fin.ext
    change s.card-(i+1) = j+1
    dsimp [j]; omega
  have h1 : (⟨i+1,hi⟩ : Fin s.card).rev = ⟨j,by omega⟩ := by
    apply Fin.ext
    rfl
  change Adj α β (p (⟨i,by omega⟩ : Fin s.card).rev).val (p (⟨i+1,hi⟩ : Fin s.card).rev).val
  rw [h0,h1]
  exact (cubeGraph α β).adj_symm (hp j hj)

/-- A traversal and its reversal differ at their first position on a sample of size at least two. -/
theorem reverse_ne {d : ℕ} {s : Finset (Vertex d)} (hs : 2 ≤ s.card) (p : Fin s.card ≃ ↥s) :
    Fin.revPerm.trans p ≠ p := by
  intro h
  let i : Fin s.card := ⟨0,by omega⟩
  have he : p i.rev = p i := Equiv.congr_fun h i
  have hval := congrArg Fin.val (p.injective he)
  change s.card-(0+1) = 0 at hval
  omega

/-- Recovering the prefix from an ordering makes the chosen extensions injective. -/
theorem orientedCount_of_residual {d : ℕ} (α β : ℝ) (s : Finset (Vertex d))
    (k b : ℕ) (hk : 0 < k) (hs : 2 ≤ s.card)
    (branch : ∀ u ∈ s, b+k ≤ (s.filter ((cubeGraph α β).Adj u)).card)
    (residual : ResidualTraversals (cubeGraph α β) s k) :
    b ^ (k-1) ≤ Nat.card {p : Fin s.card ≃ ↥s // pathOrdering α β s p} := by
  classical
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  obtain ⟨f,hfinj,hf⟩ := prefix_family z hz branch (k-1) (by omega)
  have horder (x : Fin (k-1) → Fin b) :
      ∃ p : {p : Fin s.card ≃ ↥s // pathOrdering α β s p},
        f x <+: List.ofFn (fun i ↦ (p.val i).val) := by
    obtain ⟨hl,hn,hsub,hc⟩ := hf x
    have hne : f x ≠ [] := by intro h; simp [h] at hl
    obtain ⟨w,hwn,hws,hwc,hprefix⟩ :=
      extend_prefix residual (f x) hne (by omega) hn hsub hc
    obtain ⟨e,he⟩ := ordering_of_list w hwn hws
    have hc' : (List.ofFn fun i ↦ (e i).val).IsChain (Adj α β) := by rw [he]; exact hwc
    refine ⟨⟨e, List.isChain_ofFn.mp hc'⟩, ?_⟩
    simpa only [he] using hprefix
  choose e hprefix using horder
  have he : Function.Injective e := by
    intro x y hxy
    apply hfinj
    have recover (u) : (List.ofFn (fun i ↦ ((e u).val i).val)).take (k-1+1) = f u := by
      obtain ⟨t,ht⟩ := hprefix u
      rw [← ht, ← (hf u).1]
      simp
    rw [← recover x, ← recover y, hxy]
  simpa only [Nat.card_fun, Nat.card_fin] using Nat.card_le_card_of_injective e he

/-- The statement counts each reversal pair once whenever the sample has at least two vertices. -/
theorem pathCount_of_residual {d : ℕ} (α β : ℝ) (s : Finset (Vertex d))
    (k b : ℕ) (hk : 0 < k) (hs : 2 ≤ s.card)
    (branch : ∀ u ∈ s, b+k ≤ (s.filter ((cubeGraph α β).Adj u)).card)
    (residual : ResidualTraversals (cubeGraph α β) s k) :
    b ^ (k-1) / 2 ≤ pathCount α β s := by
  have hb := orientedCount_of_residual α β s k b hk hs branch residual
  simpa [pathCount, show ¬s.card ≤ 1 by omega] using Nat.div_le_div_right hb

/-- Restrict an ambient set of vertices to the subtype of a sample. -/
private def restrictSet (s A : Finset V) : Finset ↥s :=
  s.attach.filter (fun v ↦ v.val ∈ A)

private theorem restrict_card (s A : Finset V) :
    (restrictSet s A).card = (s ∩ A).card := by
  classical
  have he : (restrictSet s A).map (Function.Embedding.subtype _) = s ∩ A := by
    ext v
    constructor
    · intro hv
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hv
      exact Finset.mem_inter.mpr ⟨x.property, (Finset.mem_filter.mp hx).2⟩
    · intro hv
      obtain ⟨hvs,hvA⟩ := Finset.mem_inter.mp hv
      exact Finset.mem_map.mpr ⟨⟨v,hvs⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,hvA⟩,rfl⟩
  rw [← he, Finset.card_map]

private theorem restrict_inter (s A B : Finset V) :
    restrictSet s A ∩ restrictSet s B = restrictSet s (A ∩ B) := by
  ext v
  simp [restrictSet]

/-- The codegree upper bound controls independent sets inside the full sample. -/
private theorem small_independent {d n : ℕ} (s : Finset (Vertex d)) (hs : s.card = n)
    (hn : 10000 ≤ n) (reg : CriticalSample.regular n s) (A : Finset (Vertex d))
    (hAs : A ⊆ s) (hi : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬Adj 1 (1/2) x y) :
    A.card ≤ n/10 := by
  classical
  let T := restrictSet s A
  let N (x : ↥s) := restrictSet s (Overlap.neighbors x.val)
  have hind : ∀ i ∈ T, Disjoint (N i) T := by
    intro i hiT
    apply Finset.disjoint_left.mpr
    intro j hjN hjT
    have hiA : i.val ∈ A := (Finset.mem_filter.mp hiT).2
    have hjA : j.val ∈ A := (Finset.mem_filter.mp hjT).2
    have hij : Adj 1 (1/2) i.val j.val := (Finset.mem_filter.mp (Finset.mem_filter.mp hjN).2).2
    exact hi _ hiA _ hjA (by intro h; simp [Adj,h] at hij) hij
  have h := HammingDegreeBound.independent_set_bound N T (by simpa [hs] using (show (10000:ℝ) ≤ n by exact_mod_cast hn)) hind
    (by
      intro i _
      dsimp [N]
      rw [restrict_card, Fintype.card_coe, hs]
      linarith [(reg.1 _ i.property).1])
    (by
      intro i _ j _ hne
      dsimp [N]
      rw [restrict_inter, restrict_card, Fintype.card_coe, hs]
      linarith [(reg.2 _ i.property _ j.property (fun h ↦ hne (Subtype.ext h))).2])
  rw [show T.card = A.card by simp [T, restrict_card, Finset.inter_eq_right.mpr hAs],
    Fintype.card_coe, hs] at h
  have h' : (A.card:ℝ) * 10 ≤ n := by linarith
  exact Nat.le_div_iff_mul_le (by decide) |>.mpr (by exact_mod_cast h')

/-- Hypotheses of the finite Hamiltonian-cycle criterion, in its anchored-path form. -/
def AnchoredCriterion (W : Type*) [Fintype W] [DecidableEq W] : Prop :=
  ∀ (H : SimpleGraph W) [DecidableRel H.Adj] (m : ℕ), 2 ≤ Fintype.card W →
    (∀ x y : W, x ≠ y → m ≤ (H.neighborFinset x ∩ H.neighborFinset y).card) →
    (∀ A : Finset W, (∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬H.Adj x y) → A.card ≤ m) →
    ∀ z : W, ∃ q : List W, q.Nodup ∧ q.toFinset = Finset.univ ∧
      q.head? = some z ∧ q.IsChain H.Adj

/-- Deleting fewer than n/16 vertices leaves at least n/10 common neighbors
for every pair, while every independent set still has size at most n/10. -/
theorem residual_of_regular {d n : ℕ} (s : Finset (Vertex d)) (hs : s.card = n)
    (hn : 10000 ≤ n) (reg : CriticalSample.regular n s)
    (criterion : ∀ r : Finset (Vertex d), AnchoredCriterion ↥r) :
    ResidualTraversals (cubeGraph 1 (1/2)) s (n/16) := by
  classical
  intro D hDs hD z hz
  let r := s \ D
  let H := (cubeGraph (d := d) 1 (1/2)).comap (Subtype.val : ↥r → Vertex d)
  have hrs : r ⊆ s := Finset.sdiff_subset
  have hnR : 2 ≤ Fintype.card ↥r := by
    rw [Fintype.card_coe]
    have h := Finset.card_sdiff_add_card_eq_card hDs
    change 2 ≤ (s \ D).card
    omega
  have hrow (x : ↥r) : H.neighborFinset x = restrictSet r (Overlap.neighbors x.val) := by
    ext v
    rw [SimpleGraph.mem_neighborFinset]
    simp [restrictSet, Overlap.neighbors, H, cubeGraph, SimpleGraph.comap]
  have hc (x y : ↥r) (hxy : x ≠ y) : n/10 ≤ (H.neighborFinset x ∩ H.neighborFinset y).card := by
    let B := Overlap.neighbors x.val ∩ Overlap.neighbors y.val
    have hreg := (reg.2 _ (hrs x.property) _ (hrs y.property) (fun h ↦ hxy (Subtype.ext h))).1
    have hr : 24*n ≤ 100*(s ∩ B).card := by
      have hr' : (24:ℝ)*n ≤ 100*(s ∩ B).card := by dsimp [B]; linarith
      exact_mod_cast hr'
    have hinter : r ∩ B = (s ∩ B) \ D := by ext v; simp [r]; tauto
    have h := Finset.card_le_card_sdiff_add_card (s := s ∩ B) (t := D)
    rw [hrow, hrow, restrict_inter, restrict_card]
    change n/10 ≤ (r ∩ B).card
    rw [hinter]
    omega
  have hi (S : Finset ↥r) (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬H.Adj x y) : S.card ≤ n/10 := by
    let A := S.map (Function.Embedding.subtype _)
    have hAs : A ⊆ s := by
      intro v hv
      obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hv
      exact hrs x.property
    have hind (x) (hx : x ∈ A) (y) (hy : y ∈ A) (hxy : x ≠ y) : ¬Adj 1 (1/2) x y := by
      obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hy
      exact hS _ hu _ hv (fun he ↦ hxy (congrArg Subtype.val he))
    simpa [A] using small_independent s hs hn reg A hAs hind
  obtain ⟨q,hnd,hcov,hh,hch⟩ := criterion r H (n/10) hnR hc hi ⟨z,hz⟩
  refine ⟨q.map Subtype.val, hnd.map Subtype.val_injective, ?_, ?_, ?_⟩
  · ext v
    simp only [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨u,_,rfl⟩
      exact u.property
    · intro hv
      exact ⟨⟨v,hv⟩, List.mem_toFinset.mp (by rw [hcov]; exact Finset.mem_univ _), rfl⟩
  · rw [List.head?_map, hh]; rfl
  · exact (List.isChain_map _).mpr hch

/-- The explicit lower bound on the number of paths in a regular sample. -/
theorem pathCount_regular_prefix {d n : ℕ} (s : Finset (Vertex d)) (hn : 10000 ≤ n)
    (hs : s.card = n) (reg : CriticalSample.regular n s)
    : (n/3)^(n/16-1)/2 ≤ pathCount 1 (1/2) s := by
  classical
  have hbranch (u) (hu : u ∈ s) :
      n/3 + n/16 ≤ (s.filter ((cubeGraph 1 (1/2)).Adj u)).card := by
    have hset : s.filter ((cubeGraph 1 (1/2)).Adj u) = s ∩ Overlap.neighbors u := by
      ext v; simp [cubeGraph, Overlap.neighbors]
    rw [hset]
    have hr : 49*n ≤ 100*(s ∩ Overlap.neighbors u).card := by
      have hr' : (49:ℝ)*n ≤ 100*(s ∩ Overlap.neighbors u).card := by linarith [(reg.1 _ hu).1]
      exact_mod_cast hr'
    omega
  have criterion (r : Finset (Vertex d)) : AnchoredCriterion ↥r := by
    intro H _ m hsize hcommon hind z
    exact HammingHamilton.anchored_traversal H m hsize hcommon hind z
  exact pathCount_of_residual 1 (1/2) s _ _ (by omega) (by omega) hbranch
    (residual_of_regular s hs hn reg criterion)

/-- Deterministic polynomial lower bound on every regular sample. -/
theorem pathCount_regular {d n : ℕ} (s : Finset (Vertex d))
    (C : ℕ) (hn : 10000 ≤ n) (hlong : 2*(C+1) ≤ n/16-1)
    (hs : s.card = n) (reg : CriticalSample.regular n s) :
    n^C ≤ pathCount 1 (1/2) s :=
  (HammingDegreeBound.prefix_count_superpolynomial n C (by omega) hlong).trans
    (pathCount_regular_prefix s hn hs reg)

end OMA.S_mo_338603.PathExtensions
end

section
namespace HammingDegreeBound

/-- The path prefix count at the critical radius also gives the explicit
bound from the written proof. The ceiling in the exponent works for every
sample size, including sizes that are not multiples of twenty. -/
theorem prefix_count_quantitative (n : ℕ) (hn : 10000 ≤ n) :
    n ^ ((n + 19) / 20) ≤ (n / 3) ^ (n / 16 - 1) / 2 := by
  let b := n / 3
  let blocks := (n / 16 - 1) / 6
  have hb : 1024 ≤ b := by dsimp [b]; omega
  have hround : n ≤ 4 * b := by dsimp [b]; omega
  have hpower : n ^ 5 ≤ b ^ 6 := by
    calc
      n ^ 5 ≤ (4 * b) ^ 5 := Nat.pow_le_pow_left hround 5
      _ = 1024 * b ^ 5 := by rw [mul_pow]; norm_num
      _ ≤ b * b ^ 5 := Nat.mul_le_mul_right _ hb
      _ = b ^ 6 := by ring
  have hblocks : (n + 19) / 20 + 1 ≤ 5 * blocks := by dsimp [blocks]; omega
  have hexp : 6 * blocks ≤ n / 16 - 1 := by dsimp [blocks]; omega
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2
  calc
    n ^ ((n + 19) / 20) * 2 ≤ n ^ ((n + 19) / 20 + 1) := by
      rw [pow_succ]
      exact Nat.mul_le_mul_left _ (by omega)
    _ ≤ n ^ (5 * blocks) := Nat.pow_le_pow_right (by omega) hblocks
    _ ≤ b ^ (6 * blocks) := by
      rw [pow_mul, pow_mul]
      exact Nat.pow_le_pow_left hpower blocks
    _ ≤ b ^ (n / 16 - 1) := Nat.pow_le_pow_right (by omega) hexp

end HammingDegreeBound
end

section
namespace OMA.S_mo_338603

open Filter
open scoped Topology

/-- The explicit lower bound follows with high probability from the raw
deterministic prefix count on a regular sample. -/
theorem quantitative_limit_of_prefix
    (hprefix : ∀ {d n : ℕ} (s : Finset (Vertex d)), 10000 ≤ n → s.card = n →
      CriticalSample.regular n s → (n/3)^(n/16-1)/2 ≤ pathCount 1 (1/2) s)
    {d : ℕ → ℕ} (hd : growsFasterThanLog d) :
    Tendsto (fun n ↦ pathProbability 1 (1/2) (d n) n (n ^ ((n+19)/20))) atTop (𝓝 1) := by
  apply CriticalSample.path_limit_of_regular hd
  filter_upwards [eventually_ge_atTop 10000] with n hn
  intro s hs hreg
  exact (HammingDegreeBound.prefix_count_quantitative n hn).trans (hprefix s hn hs hreg)

/-- At the strict half-distance cutoff, the Hamiltonian path count reaches
at least n raised to the ceiling of n/20 with probability tending to one. -/
theorem critical_quantitative {d : ℕ → ℕ} (hd : growsFasterThanLog d) :
    Tendsto (fun n ↦ pathProbability 1 (1/2) (d n) n (n ^ ((n+19)/20))) atTop (𝓝 1) :=
  quantitative_limit_of_prefix (fun s hn hs hr => PathExtensions.pathCount_regular_prefix s hn hs hr) hd

end OMA.S_mo_338603
end

section
/-! # The three Hamming graph limits

Source: https://mathoverflow.net/questions/338603
Credit: @priit2000
-/

open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_338603.main := by
  apply OMA.S_mo_338603.all_phases_of_critical
  intro d hd
  have powers (C : ℕ) : Tendsto
      (fun n ↦ OMA.S_mo_338603.pathProbability 1 (1/2) (d n) n (n^C)) atTop (𝓝 1) := by
    apply OMA.S_mo_338603.CriticalSample.path_limit_of_regular hd
    filter_upwards [eventually_ge_atTop (10000+64*(C+2))] with n hn
    intro s hs hregular
    exact OMA.S_mo_338603.PathExtensions.pathCount_regular s C (by omega) (by omega) hs hregular
  exact ⟨by simpa using powers 0, fun C _ ↦ powers C⟩
end
