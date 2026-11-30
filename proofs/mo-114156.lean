import OMAStatements.S_mo_114156
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Tactic.Linarith
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Normed.Module.Basic

/-! # Odd bumps supported along fibers of an irreducible surjection -/

namespace OMA.S_mo_114156.OddBump

open Set

variable {X K : Type*} [TopologicalSpace X] [TopologicalSpace K]

/-- Antisymmetrizing a Urysohn function gives an odd bump whose positive and
negative parts are supported in opposite open sets. -/
theorem exists_on_open [CompactSpace K] [T2Space K] (σ : C(K,K))
    (hσ : Function.Involutive σ) (V : Set K) (hV : IsOpen V) (hne : V.Nonempty)
    (hsep : ∀ y ∈ V, σ y ∉ V) :
    ∃ b : C(K,ℝ), (∀ y, b (σ y) = -b y) ∧ (∀ y, |b y| ≤ 1) ∧
      (∃ y, b y = 1) ∧ (∀ y, 0 < b y → y ∈ V) ∧ (∀ y, b y < 0 → σ y ∈ V) := by
  obtain ⟨y,hy⟩ := hne
  have hd : Disjoint Vᶜ ({y} : Set K) := by simpa using hy
  obtain ⟨f,hzero,hone,hbound⟩ :=
    exists_continuous_zero_one_of_isClosed hV.isClosed_compl isClosed_singleton hd
  let b : C(K,ℝ) := ⟨fun t ↦ f t - f (σ t), f.continuous.sub (f.continuous.comp σ.continuous)⟩
  refine ⟨b, ?_, ?_, ⟨y, ?_⟩, ?_, ?_⟩
  · intro t
    change f (σ t) - f (σ (σ t)) = -(f t - f (σ t))
    rw [hσ t, neg_sub]
  · intro t
    change |f t - f (σ t)| ≤ 1
    obtain ⟨ht0,ht1⟩ := hbound t
    obtain ⟨hs0,hs1⟩ := hbound (σ t)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hy1 : f y = 1 := hone (by simp)
    have hs0 : f (σ y) = 0 := hzero (hsep y hy)
    change f y - f (σ y) = 1
    rw [hy1, hs0, sub_zero]
  · intro t ht
    by_contra hout
    have h0 : f t = 0 := hzero hout
    change 0 < f t - f (σ t) at ht
    linarith [(hbound (σ t)).1]
  · intro t ht
    by_contra hout
    have h0 : f (σ t) = 0 := hzero hout
    change f t - f (σ t) < 0 at ht
    linarith [(hbound t).1]

/-- Irreducibility supplies a nonempty open set of target points whose
whole fibers lie in the prescribed open subset of the source. -/
theorem exists_odd_bump [CompactSpace X] [T2Space X] [CompactSpace K] [T2Space K]
    (p : C(X,K)) (σ : C(K,K)) (ρ : C(X,X)) (hsurj : Function.Surjective p)
    (hirr : ∀ F : Set X, IsClosed F → p '' F = Set.univ → F = Set.univ)
    (hσ : Function.Involutive σ) (hfreeρ : ∀ x, ρ x ≠ x)
    (heq : ∀ x, p (ρ x) = σ (p x)) (U : Set X) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ b : C(K,ℝ), (∀ y, b (σ y) = -b y) ∧ (∀ y, |b y| ≤ 1) ∧
      (∃ y, b y = 1) ∧ (∀ x, 0 < b (p x) → x ∈ U) ∧
      (∀ x, b (p x) < 0 → ρ x ∈ U) := by
  classical
  obtain ⟨x₀,hx₀⟩ := hne
  obtain ⟨A,B,hA,hB,hxA,hrxB,hd⟩ := t2_separation (hfreeρ x₀).symm
  let W := (U ∩ A) ∩ ρ ⁻¹' B
  have hW : IsOpen W := (hU.inter hA).inter (hB.preimage ρ.continuous)
  have hxW : x₀ ∈ W := ⟨⟨hx₀,hxA⟩,hrxB⟩
  have hWU : W ⊆ U := fun _ hx ↦ hx.1.1
  have hdisj (x) (hx : x ∈ W) : ρ x ∉ W :=
    fun hr ↦ Set.disjoint_left.mp hd hr.1.2 hx.2
  let V := (p '' Wᶜ)ᶜ
  have hV : IsOpen V := (hW.isClosed_compl.isCompact.image p.continuous).isClosed.isOpen_compl
  have hneV : V.Nonempty := by
    apply (Set.ne_univ_iff_exists_notMem _).mp
    intro h
    have : Wᶜ = Set.univ := hirr _ hW.isClosed_compl h
    have hx : x₀ ∈ Wᶜ := this.symm ▸ Set.mem_univ x₀
    exact hx hxW
  have fiber (x) (hx : p x ∈ V) : x ∈ W := by
    by_contra hout
    exact hx ⟨x,hout,rfl⟩
  have hsep (y : K) (hy : y ∈ V) : σ y ∉ V := by
    obtain ⟨x,rfl⟩ := hsurj y
    intro hs
    exact hdisj x (fiber x hy) (fiber (ρ x) (heq x ▸ hs))
  obtain ⟨b,ho,hb,hy,hpos,hneg⟩ := exists_on_open σ hσ V hV hneV hsep
  exact ⟨b,ho,hb,hy,fun x hx ↦ hWU (fiber x (hpos _ hx)),
    fun x hx ↦ hWU (fiber (ρ x) (heq x ▸ hneg _ hx))⟩

end OMA.S_mo_114156.OddBump

namespace OMA.S_mo_114156

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- The supremum norm of a continuous function on a nonempty compact
space is attained, including when the function vanishes identically. -/
theorem exists_norm_peak [Nonempty X] {E : Type*} [SeminormedAddCommGroup E]
    (g : C(X, E)) : ∃ x : X, ‖g x‖ = ‖g‖ := by
  by_contra h
  apply (lt_irrefl ‖g‖)
  apply g.norm_lt_iff_of_nonempty.mpr
  intro x
  exact lt_of_le_of_ne (g.norm_coe_le_norm x) (fun hx ↦ h ⟨x, hx⟩)

/-- A real-valued bump bounded in absolute value by one has unit
supremum norm whenever it takes the value one. -/
theorem norm_eq_one_of_peak (b : C(X, ℝ)) (k : X)
    (hb : ∀ x, |b x| ≤ 1) (hk : b k = 1) : ‖b‖ = 1 := by
  apply le_antisymm ((b.norm_le zero_le_one).mpr hb)
  simpa [hk] using b.norm_coe_le_norm k

end OMA.S_mo_114156

namespace OMA.S_mo_114156

/-- The interval from 0 to 2a lies in the ball of radius ‖a‖ about a.
Perturbing the center to z increases the bound by at most ‖z - a‖. -/
theorem scalar_bump_distance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) (a z : E) :
    ‖(2 * t) • a - z‖ ≤ ‖a‖ + ‖z - a‖ := by
  have hf : |2 * t - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hcenter : ‖(2 * t) • a - a‖ ≤ ‖a‖ := by
    have heq : (2 * t) • a - a = (2 * t - 1) • a := by rw [sub_smul, one_smul]
    rw [heq, norm_smul, Real.norm_eq_abs]
    simpa using mul_le_mul_of_nonneg_right hf (norm_nonneg a)
  calc
    ‖(2 * t) • a - z‖ ≤ ‖(2 * t) • a - a‖ + ‖a - z‖ := by
      simpa only [dist_eq_norm] using dist_triangle ((2 * t) • a) a z
    _ ≤ ‖a‖ + ‖z - a‖ := by rw [norm_sub_rev a z]; exact add_le_add hcenter le_rfl

end OMA.S_mo_114156

namespace OMA.S_mo_114156

variable {𝕜 : Type*} [RCLike 𝕜] {K X : Type*} [TopologicalSpace K] [TopologicalSpace X]
variable [CompactSpace K] [T2Space K] [CompactSpace X] [T2Space X]

/-- Near a norm peak, the signed bump produces a pullback whose distance from
the given odd function is at most its norm plus an arbitrary tolerance. -/
private theorem peak_approximation [Nonempty X] (p : C(X, K)) (σ : C(K, K)) (ρ : C(X, X))
    (hp : IsProjectiveCover p) (hσ : Function.Involutive σ) (hfree : ∀ x, ρ x ≠ x)
    (h : ∀ x, p (ρ x) = σ (p x)) (g : odd 𝕜 ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : odd 𝕜 σ, 2 * ‖g‖ ≤ ‖f‖ ∧ ‖pullback 𝕜 p σ ρ h f - g‖ ≤ ‖g‖ + ε := by
  obtain ⟨x₀, hx₀⟩ := exists_norm_peak g.val
  let a := g.val x₀
  have ha : ‖a‖ = ‖g‖ := hx₀
  let U := {x : X | ‖g.val x - a‖ < ε}
  have hU : IsOpen U := isOpen_lt (g.val.continuous.sub continuous_const).norm continuous_const
  have hne : U.Nonempty := ⟨x₀, by simpa [U, a] using hε⟩
  obtain ⟨b, hbodd, hbsize, ⟨k, hk⟩, hbpos, _⟩ :=
    OddBump.exists_odd_bump p σ ρ hp.2.1 hp.2.2 hσ hfree h U hU hne
  let F : C(K, 𝕜) := ⟨fun k => (2 * b k) • a, (continuous_const.mul b.continuous).smul continuous_const⟩
  let f : odd 𝕜 σ := ⟨F, by
    intro y
    change (2 * b (σ y)) • a = -((2 * b y) • a)
    rw [hbodd, mul_neg, neg_smul]⟩
  refine ⟨f, ?_, ?_⟩
  · have hk' : 2 * ‖g‖ = ‖F k‖ := by
      change 2 * ‖g‖ = ‖(2 * b k) • a‖
      rw [hk, mul_one, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), ha]
    exact hk'.trans_le (F.norm_coe_le_norm k)
  · let D (x : X) := ‖(2 * b (p x)) • a - g.val x‖
    have hpbound (x : X) (hx : 0 < b (p x)) : D x ≤ ‖g‖ + ε := by
      have hnear : ‖g.val x - a‖ < ε := hbpos x hx
      exact (scalar_bump_distance hx.le (abs_le.mp (hbsize (p x))).2 a (g.val x)).trans
        (add_le_add (le_of_eq ha) hnear.le)
    have heven (x : X) : D (ρ x) = D x := by
      change ‖(2 * b (p (ρ x))) • a - g.val (ρ x)‖ = _
      rw [h, hbodd, g.property, mul_neg, neg_smul, neg_sub_neg, norm_sub_rev]
    change ‖(pullback 𝕜 p σ ρ h f - g).val‖ ≤ ‖g‖ + ε
    apply (ContinuousMap.norm_le _ (add_nonneg (norm_nonneg _) hε.le)).mpr
    intro x
    change D x ≤ ‖g‖ + ε
    rcases lt_trichotomy 0 (b (p x)) with hpos | heq | hneg
    · exact hpbound x hpos
    · simpa [D, ← heq] using (g.val.norm_coe_le_norm x).trans (le_add_of_nonneg_right hε.le)
    · rw [← heven x]
      apply hpbound
      rw [h, hbodd]
      exact neg_pos.mpr hneg

/-- A linear contraction preserving distances on the pulled-back odd functions
preserves distances on the whole odd-function space. -/
theorem essential_pullback (p : C(X, K)) (σ : C(K, K)) (ρ : C(X, X))
    (hp : IsProjectiveCover p) (hσ : Function.Involutive σ) (hfree : ∀ x, ρ x ≠ x)
    (h : ∀ x, p (ρ x) = σ (p x)) {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    (r : odd 𝕜 ρ →L[𝕜] Z) (hr : ‖r‖ ≤ 1)
    (hi : Isometry (fun f : odd 𝕜 σ => r (pullback 𝕜 p σ ρ h f))) : Isometry r := by
  have contract (v : odd 𝕜 ρ) : ‖r v‖ ≤ ‖v‖ := calc
    _ ≤ ‖r‖ * ‖v‖ := r.le_opNorm _
    _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hr (norm_nonneg _)
    _ = _ := one_mul _
  apply AddMonoidHomClass.isometry_of_norm r
  intro g
  apply le_antisymm (contract g)
  cases isEmpty_or_nonempty X with
  | inl hX =>
    have hg : g = 0 := Subtype.ext (ContinuousMap.ext fun x => isEmptyElim x)
    simp [hg]
  | inr hX =>
    by_contra! hbad
    let ε := (‖g‖ - ‖r g‖) / 2
    have hε : 0 < ε := half_pos (sub_pos.mpr hbad)
    obtain ⟨f, hf, hdist⟩ := peak_approximation p σ ρ hp hσ hfree h g hε
    let v := pullback 𝕜 p σ ρ h f
    have hnorm : ‖r v‖ = ‖f‖ := by simpa [v] using hi.dist_eq f 0
    have htri : ‖r v‖ ≤ ‖v - g‖ + ‖r g‖ := calc
      _ = ‖r (v - g) + r g‖ := by rw [map_sub, sub_add_cancel]
      _ ≤ ‖r (v - g)‖ + ‖r g‖ := norm_add_le _ _
      _ ≤ _ := add_le_add (contract (v - g)) le_rfl
    change ‖v - g‖ ≤ ‖g‖ + (‖g‖ - ‖r g‖) / 2 at hdist
    linarith

end OMA.S_mo_114156

theorem OMA.solution : type_of% @OMA.S_mo_114156.main := by
  intro 𝕜 _ X K _ _ _ _ _ _ p σ ρ hp hσ _ _ hfree h Z _ _ r hr hi
  exact OMA.S_mo_114156.essential_pullback p σ ρ hp hσ hfree h r hr hi
