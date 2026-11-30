import OMAStatements.S_mo_409299
import Mathlib.Topology.Sets.VietorisTopology
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.Combination
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Path
import Mathlib.Tactic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Separation.Hausdorff

section

open Set TopologicalSpace

namespace MO409299

/-- A continuous path that ends at its target and starts elsewhere first hits
the target at a positive time. -/
theorem first_hit {Y : Type*} [TopologicalSpace Y] [T1Space Y]
    (path : unitInterval → Y) (target : Y) (hc : Continuous path)
    (hstart : path 0 ≠ target) (hend : path 1 = target) :
    ∃ t : unitInterval, 0 < t ∧ path t = target ∧
      ∀ u < t, path u ≠ target := by
  let hits := path ⁻¹' {target}
  have hclosed : IsClosed hits := isClosed_singleton.preimage hc
  have hone : (1 : unitInterval) ∈ hits := hend
  obtain ⟨t, ht⟩ := hclosed.isCompact.exists_isLeast ⟨1, hone⟩
  have hzero : t ≠ 0 := by
    rintro rfl
    exact hstart ht.1
  refine ⟨t, bot_lt_iff_ne_bot.mpr hzero, ht.1, ?_⟩
  intro u hut hu
  exact (not_le_of_gt hut) (ht.2 hu)

/-- Before the terminal time use the whole compact set on the path. At the
terminal time prescribe the singleton of the source point. -/
noncomputable def endpointFiber {X T : Type*} [TopologicalSpace X]
    (path : T → Compacts X) (terminal : T) (p : X × T) : Set X := by
  classical
  exact if p.2 = terminal then {p.1} else (path p.2 : Set X)

/-- Continuity in the Vietoris topology makes the prescribed endpoint family
lower semicontinuous whenever the terminal compact set covers the whole space. -/
theorem endpointFiber_lowerSemicontinuous {X T : Type*}
    [TopologicalSpace X] [TopologicalSpace T] [T1Space T]
    (path : T → Compacts X) (terminal : T) (hc : Continuous path)
    (hend : (path terminal : Set X) = univ) (U : Set X) (hU : IsOpen U) :
    IsOpen {p : X × T | (endpointFiber path terminal p ∩ U).Nonempty} := by
  classical
  let hit : Set T := {t | ((path t : Set X) ∩ U).Nonempty}
  have hhit : IsOpen hit := (Compacts.isOpen_inter_nonempty_of_isOpen hU).preimage hc
  have hneq : IsOpen ({terminal}ᶜ : Set T) := isClosed_singleton.isOpen_compl
  have hform :
      {p : X × T | (endpointFiber path terminal p ∩ U).Nonempty} =
        (Prod.snd ⁻¹' (hit ∩ {terminal}ᶜ)) ∪ (U ×ˢ hit) := by
    ext ⟨x, t⟩
    by_cases h : t = terminal
    · subst t
      simp [endpointFiber, hit, Set.Nonempty]
      intro hx
      exact ⟨x, show x ∈ (path terminal : Set X) from hend.symm ▸ mem_univ x, hx⟩
    · simp [endpointFiber, hit, h]
  rw [hform]
  exact ((hhit.inter hneq).preimage continuous_snd).union (hU.prod hhit)

end MO409299

end


section

namespace OMA.S_mo_409299.VanDeVelConvexity

open Set TopologicalSpace
open scoped ENNReal

variable {X : Type*} [MetricSpace X] (C : VanDeVelConvexity X)

theorem subset_hull (A : Set X) : A ⊆ hull C.convexSets A :=
  subset_sInter fun _ h ↦ h.2

theorem hull_min {A B : Set X} (hAB : A ⊆ B) (hB : B ∈ C.convexSets) :
    hull C.convexSets A ⊆ B := sInter_subset_of_mem ⟨hB, hAB⟩

theorem hull_mem (A : Set X) : hull C.convexSets A ∈ C.convexSets :=
  C.sInter_mem _ fun _ h ↦ h.1

theorem hull_mono {A B : Set X} (hAB : A ⊆ B) :
    hull C.convexSets A ⊆ hull C.convexSets B :=
  C.hull_min (hAB.trans (C.subset_hull B)) (C.hull_mem B)

theorem hull_eq_of_mem {A : Set X} (hA : A ∈ C.convexSets) :
    hull C.convexSets A = A := (C.hull_min Subset.rfl hA).antisymm (C.subset_hull A)

/-- Metric compatibility makes the closure of a convex set convex. -/
theorem closure_mem {A : Set X} (hA : A ∈ C.convexSets) :
    closure A ∈ C.convexSets := by
  have hle : hull C.convexSets (closure A) ⊆ closure A := by
    nth_rw 2 [Metric.closure_eq_iInter_thickening A]
    apply subset_iInter₂
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := C.compatible ε hε
    exact (C.hull_mono (Metric.closure_subset_thickening hδ A)).trans (h A hA)
  rw [← hle.antisymm (C.subset_hull (closure A))]
  exact C.hull_mem _

/-- Intersection of all closed convex supersets. -/
def closedHull (A : Set X) : Set X :=
  ⋂₀ {B : Set X | B ∈ C.convexSets ∧ IsClosed B ∧ A ⊆ B}

theorem closedHull_eq (A : Set X) : C.closedHull A = closure (hull C.convexSets A) := by
  apply Subset.antisymm
  · exact sInter_subset_of_mem ⟨C.closure_mem (C.hull_mem A), isClosed_closure,
      (C.subset_hull A).trans subset_closure⟩
  · exact subset_sInter fun B hB ↦ hB.2.1.closure_subset_iff.mpr (C.hull_min hB.2.2 hB.1)

theorem closedHull_mem (A : Set X) : C.closedHull A ∈ C.convexSets := by
  rw [C.closedHull_eq]
  exact C.closure_mem (C.hull_mem A)

theorem subset_closedHull (A : Set X) : A ⊆ C.closedHull A := by
  rw [C.closedHull_eq]
  exact (C.subset_hull A).trans subset_closure

theorem closedHull_singleton (x : X) : C.closedHull {x} = {x} := by
  rw [C.closedHull_eq, C.hull_eq_of_mem (C.singleton_mem x), isClosed_singleton.closure_eq]

theorem closedHull_univ : C.closedHull univ = univ :=
  Set.eq_univ_of_univ_subset (C.subset_closedHull univ)

private theorem hull_infEDist_le {δ ε : ℝ}
    (hc : ∀ A ∈ C.convexSets, hull C.convexSets (Metric.thickening δ A) ⊆ Metric.thickening ε A)
    {s t : Set X} (hst : Metric.hausdorffEDist s t < ENNReal.ofReal δ) :
    ∀ x ∈ hull C.convexSets s, Metric.infEDist x (hull C.convexSets t) ≤ ENNReal.ofReal ε := by
  have hst' : s ⊆ Metric.thickening δ t := fun x hx ↦
    (Metric.infEDist_le_hausdorffEDist_of_mem hx).trans_lt hst
  have hs : s ⊆ Metric.thickening δ (hull C.convexSets t) :=
    hst'.trans (Metric.thickening_subset_of_subset δ (C.subset_hull t))
  have hh := (C.hull_mono hs).trans (hc _ (C.hull_mem t))
  exact fun x hx ↦ (Metric.mem_thickening_iff_infEDist_lt.mp (hh hx)).le

/-- On a compact metric space the closed hull takes compact sets to compact sets. -/
noncomputable def compactHull [CompactSpace X] (s : Compacts X) : Compacts X :=
  ⟨C.closedHull s, by rw [C.closedHull_eq]; exact isClosed_closure.isCompact⟩

/-- The induced hull on the compact hyperspace is uniformly continuous in Hausdorff
extended distance, including at the empty set. -/
theorem uniformContinuous_compactHull [CompactSpace X] : UniformContinuous C.compactHull := by
  apply EMetric.uniformContinuous_iff.mpr
  intro ε hε
  obtain ⟨r, hr, hrε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  obtain ⟨δ, hδ, hc⟩ := C.compatible r hr'
  refine ⟨ENNReal.ofReal δ, ENNReal.ofReal_pos.mpr hδ, fun {s t} hst ↦ ?_⟩
  change Metric.hausdorffEDist (C.closedHull s) (C.closedHull t) < ε
  rw [C.closedHull_eq, C.closedHull_eq, Metric.hausdorffEDist_closure]
  apply lt_of_le_of_lt _ hrε
  rw [← ENNReal.ofReal_coe_nnreal]
  apply Metric.hausdorffEDist_le_of_infEDist (C.hull_infEDist_le hc hst)
  exact C.hull_infEDist_le hc (by rwa [Metric.hausdorffEDist_comm])

theorem continuous_compactHull [CompactSpace X] : Continuous C.compactHull :=
  C.uniformContinuous_compactHull.continuous

end OMA.S_mo_409299.VanDeVelConvexity

end


section

open TopologicalSpace

namespace MO409299

variable {X T Y : Type*} [TopologicalSpace X] [TopologicalSpace T] [TopologicalSpace Y]
    [CompactSpace X]

/-- The image of the compact source at parameter `t`. -/
def compactImage (H : X × T → Y) (hH : Continuous H) (t : T) : Compacts Y :=
  (⊤ : Compacts X).map (fun x ↦ H (x, t)) (hH.comp (continuous_id.prodMk continuous_const))

theorem coe_compactImage (H : X × T → Y) (hH : Continuous H) (t : T) :
    (compactImage H hH t : Set Y) = Set.range (fun x ↦ H (x, t)) := by
  simp [compactImage, Compacts.coe_map]

/-- Joint continuity induces Vietoris continuity of the compact images. -/
theorem continuous_compactImage (H : X × T → Y) (hH : Continuous H) :
    Continuous (compactImage H hH) := by
  exact Continuous.compacts_map' (f := fun _ : T ↦ (⊤ : Compacts X))
    (g := fun t x ↦ H (x, t)) continuous_const (hH.comp continuous_swap)

theorem compactImage_eq_singleton [Nonempty X] (H : X × T → Y) (hH : Continuous H)
    (t : T) (p : Y) (h : ∀ x, H (x, t) = p) : compactImage H hH t = {p} := by
  apply Compacts.ext
  simp [coe_compactImage, h]

theorem compactImage_eq_top (H : X × T → X) (hH : Continuous H)
    (t : T) (h : ∀ x, H (x, t) = x) : compactImage H hH t = ⊤ := by
  apply Compacts.ext
  simp [coe_compactImage, h]

end MO409299

end


section

namespace MO409299

open Set Topology TopologicalSpace Filter OMA.S_mo_409299
open scoped ENNReal

/-- Before the first time that the closed convex hull of the contracted image fills X,
there are proper compact convex sets arbitrarily close to all of X in Hausdorff distance. -/
theorem exists_proper_dense_convex {X : Type*} [MetricSpace X] [CompactSpace X] [Nontrivial X]
    (C : VanDeVelConvexity X) (p : X) (H : X × unitInterval → X) (hH : Continuous H)
    (hzero : ∀ x, H (x,0) = p) (hone : ∀ x, H (x,1) = x)
    {δ : ℝ} (hδ : 0 < δ) : ∃ A : Set X, A ∈ C.convexSets ∧ IsCompact A ∧
      A ≠ univ ∧ univ ⊆ Metric.thickening δ A := by
  let P : unitInterval → Compacts X := C.compactHull ∘ compactImage H hH
  have hP : Continuous P := C.continuous_compactHull.comp (continuous_compactImage H hH)
  have hend : P 1 = ⊤ := by
    change C.compactHull (compactImage H hH 1) = ⊤
    rw [compactImage_eq_top H hH 1 hone]
    exact SetLike.coe_injective C.closedHull_univ
  have hstart : P 0 ≠ ⊤ := by
    intro he
    change C.compactHull (compactImage H hH 0) = ⊤ at he
    rw [compactImage_eq_singleton H hH 0 p hzero] at he
    obtain ⟨q, hq⟩ := exists_ne p
    have hset := congrArg SetLike.coe he
    change C.closedHull {p} = univ at hset
    rw [C.closedHull_singleton p] at hset
    apply hq
    exact (show q ∈ ({p} : Set X) from hset.symm ▸ mem_univ q)
  obtain ⟨t, ht, htop, hbefore⟩ := first_hit P ⊤ hP hstart hend
  have hleft : t ∈ closure (Iio t) := by
    rw [closure_Iio' (show (Iio t).Nonempty from ⟨0, ht⟩)]
    exact le_refl t
  have hnear : ∀ᶠ u in 𝓝 t, edist (P u) (P t) < ENNReal.ofReal δ :=
    hP.continuousAt (Metric.eball_mem_nhds _ (ENNReal.ofReal_pos.mpr hδ))
  obtain ⟨u, hu, hclose⟩ := ((mem_closure_iff_frequently.mp hleft).and_eventually hnear).exists
  refine ⟨P u, C.closedHull_mem _, (P u).isCompact,
    fun he ↦ hbefore u hu (SetLike.coe_injective he), ?_⟩
  intro x hx
  rw [htop, edist_comm] at hclose
  change Metric.hausdorffEDist (univ : Set X) (P u : Set X) < ENNReal.ofReal δ at hclose
  exact Metric.mem_thickening_iff_infEDist_lt.mpr
    ((Metric.infEDist_le_hausdorffEDist_of_mem hx).trans_lt hclose)

end MO409299

end


section

namespace MO409299

open OMA.S_mo_409299

/-- Retracting the linear contraction of the distance-function embedding
gives a homotopy from a constant to the identity of a compact metric AR. -/
theorem exists_contraction_of_metricAR {X : Type*} [MetricSpace X] [CompactSpace X]
    (hAR : IsMetricAR X) :
    ∃ (p : X) (H : X × unitInterval → X), Continuous H ∧
      (∀ x, H (x, 0) = p) ∧ (∀ x, H (x, 1) = x) := by
  let d : C(X × X, ℝ) := ⟨fun z ↦ dist z.1 z.2, continuous_fst.dist continuous_snd⟩
  let e : C(X, C(X, ℝ)) := d.curry
  have hinj : Function.Injective e := by
    intro x y he
    have hd := congrArg (fun f : C(X, ℝ) ↦ f y) he
    change dist x y = dist y y at hd
    simpa using hd
  obtain ⟨r, hr, hleft⟩ := hAR C(X, ℝ) e (e.continuous.isClosedEmbedding hinj)
  refine ⟨r 0, fun z ↦ r ((z.2 : ℝ) • e z.1), ?_, ?_, ?_⟩
  · exact hr.comp ((continuous_subtype_val.comp continuous_snd).smul
      (e.continuous.comp continuous_fst))
  · intro x
    simp
  · intro x
    simpa using hleft x

end MO409299

end


section

open Set Filter
open scoped Topology

namespace MO409299

/-- Some positive uniform neighborhood of the identity consists entirely of surjections. -/
def EpsilonSurjective (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ f : X → X, Continuous f →
    (∀ x, dist (f x) x < ε) → Function.Surjective f

variable {X T : Type*} [PseudoMetricSpace X] [CompactSpace X] [TopologicalSpace T]

/-- Joint continuity and compactness of the space give a uniform neighborhood in the parameter. -/
theorem eventually_near_id (F : T × X → X) (hF : Continuous F) (t₀ : T)
    (hid : ∀ x, F (t₀, x) = x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 t₀, ∀ x, dist (F (t, x)) x < ε := by
  let B := {p : T × X | ε ≤ dist (F p) p.2}
  have hB : IsClosed B := isClosed_le continuous_const (hF.dist continuous_snd)
  have hp : IsClosed (Prod.fst '' B) := isClosedMap_fst_of_compactSpace B hB
  have hn : t₀ ∈ (Prod.fst '' B)ᶜ := by
    rintro ⟨⟨t, x⟩, hbad, rfl⟩
    exact hε.not_ge (by simpa [B, hid] using hbad)
  filter_upwards [hp.isOpen_compl.mem_nhds hn] with t ht x
  apply lt_of_not_ge
  exact fun hx => ht ⟨(t, x), hx, rfl⟩

/-- A parameter at which the identity is reached is surrounded by onto maps. -/
theorem eventually_surjective (hX : EpsilonSurjective X) (F : T × X → X) (hF : Continuous F)
    (t₀ : T) (hid : ∀ x, F (t₀, x) = x) :
    ∀ᶠ t in 𝓝 t₀, Function.Surjective (fun x => F (t, x)) := by
  obtain ⟨ε, hε, hsur⟩ := hX
  filter_upwards [eventually_near_id F hF t₀ hid hε] with t ht
  exact hsur _ (hF.comp (continuous_const.prodMk continuous_id)) ht

/-- The omitted point can depend on the parameter, as can the non-surjective image. -/
theorem not_epsilonSurjective_of_omitted (F : T × X → X) (hF : Continuous F)
    {t₀ : T} (hid : ∀ x, F (t₀, x) = x) {s : Set T} (ht₀ : t₀ ∈ closure s)
    (homit : ∀ t ∈ s, ∃ y, ∀ x, F (t, x) ≠ y) : ¬EpsilonSurjective X := by
  intro hX
  obtain ⟨t, ht, hs⟩ := ((mem_closure_iff_frequently.mp ht₀).and_eventually
    (eventually_surjective hX F hF t₀ hid)).exists
  obtain ⟨y, hy⟩ := homit t ht
  obtain ⟨x, hx⟩ := hs y
  exact hy x hx

/-- Applied to a homotopy of a compact metric space on the ordinary unit interval. -/
theorem not_epsilonSurjective_of_earlier_omission (F : unitInterval × X → X)
    (hF : Continuous F) {t₀ : unitInterval} (ht₀ : 0 < t₀)
    (hid : ∀ x, F (t₀, x) = x) (homit : ∀ t < t₀, ∃ y, ∀ x, F (t, x) ≠ y) :
    ¬EpsilonSurjective X := by
  apply not_epsilonSurjective_of_omitted F hF hid (s := Iio t₀) _ homit
  rw [closure_Iio' (show (Iio t₀).Nonempty from ⟨0, ht₀⟩)]
  exact le_refl t₀

/-- When a selection theorem supplies a jointly continuous point of each value, singleton
endpoint values and an omitted point on each earlier slice force the obstruction. -/
theorem not_epsilonSurjective_of_selection (A : T × X → Set X)
    (F : T × X → X) (hF : Continuous F) (hmem : ∀ p, F p ∈ A p)
    {t₀ : T} (hpoint : ∀ x, A (t₀, x) = {x}) {early : Set T}
    (ht : t₀ ∈ closure early) (homit : ∀ t ∈ early, ∃ y, ∀ x, y ∉ A (t, x)) :
    ¬ EpsilonSurjective X := by
  refine not_epsilonSurjective_of_omitted F hF (t₀ := t₀) ?_ ht ?_
  · intro x
    simpa [hpoint] using hmem (t₀, x)
  · intro t h
    obtain ⟨y, hy⟩ := homit t h
    exact ⟨y, fun x he => hy x (he ▸ hmem (t, x))⟩

end MO409299

end


section

namespace MO409299

/-- A homeomorphism of compact metric spaces transports the surjectivity condition
by conjugating self-maps and using uniform continuity of the inverse. -/
theorem EpsilonSurjective.of_homeomorph {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [CompactSpace X] (hX : EpsilonSurjective X) (e : X ≃ₜ Y) : EpsilonSurjective Y := by
  have : CompactSpace Y := e.compactSpace
  obtain ⟨ε, hε, hsurj⟩ := hX
  have huc := CompactSpace.uniformContinuous_of_continuous e.symm.continuous
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuous_iff.mp huc ε hε
  refine ⟨δ, hδ, fun f hf hclose ↦ ?_⟩
  have hnear (x : X) : dist (e.symm (f (e x))) x < ε := by
    simpa using hdist (hclose (e x))
  have honto := hsurj (e.symm ∘ f ∘ e) (e.symm.continuous.comp (hf.comp e.continuous)) hnear
  intro y
  obtain ⟨x, hx⟩ := honto (e.symm y)
  exact ⟨e x, e.symm.injective hx⟩

theorem EpsilonSurjective.homeomorph_iff {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [CompactSpace X] (e : X ≃ₜ Y) : EpsilonSurjective X ↔ EpsilonSurjective Y := by
  have : CompactSpace Y := e.compactSpace
  exact ⟨fun h ↦ h.of_homeomorph e, fun h ↦ h.of_homeomorph e.symm⟩

/-- The metric equality is the one used by `HasVanDeVelConvexity` in the problem
statement. On compact spaces, either metric gives the same surjectivity predicate. -/
theorem epsilonSurjective_metric_iff {X : Type*} [m : MetricSpace X] [CompactSpace X]
    (d : MetricSpace X)
    (ht : d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace) :
    @EpsilonSurjective X m.toPseudoMetricSpace ↔ @EpsilonSurjective X d.toPseudoMetricSpace := by
  have e (t q : TopologicalSpace X) (h : q = t) : @Homeomorph X X t q := by
    subst q
    exact @Homeomorph.refl X t
  exact @EpsilonSurjective.homeomorph_iff X X m.toPseudoMetricSpace d.toPseudoMetricSpace _
    (e _ _ ht)

end MO409299

end


section

namespace MO409299

open Set OMA.S_mo_409299

/-- Compact metric absolute retracts embed in the normed space of their real continuous
functions as a global retract. -/
theorem distanceFunctionRetraction {X : Type*} [MetricSpace X] [CompactSpace X]
    (hAR : IsMetricAR X) : ∃ (e : X → C(X, ℝ)) (R : C(X, ℝ) → X),
      Continuous e ∧ Continuous R ∧ Function.LeftInverse R e := by
  let d : C(X × X, ℝ) := ⟨fun z ↦ dist z.1 z.2, continuous_fst.dist continuous_snd⟩
  let e : C(X, C(X, ℝ)) := d.curry
  have hinj : Function.Injective e := by
    intro x y he
    have hd := congrArg (fun f : C(X, ℝ) ↦ f y) he
    change dist x y = dist y y at hd
    simpa using hd
  obtain ⟨R, hR, hfix⟩ := hAR C(X,ℝ) e (e.continuous.isClosedEmbedding hinj)
  exact ⟨e, R, e.continuous, hR, hfix⟩

/-- Switching to any candidate compatible metric preserves compactness, the AR assumption,
and the ε-surjection property of the original compact metric space. -/
theorem excludes_all_compatible_metrics {X : Type*} [m : MetricSpace X]
    [compactX : CompactSpace X] (hAR : IsMetricAR X) (hE : EpsilonSurjective X)
    (obstruction : ∀ (d : MetricSpace X), let t := d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      ∀ [@CompactSpace X t], @IsMetricAR X t → @EpsilonSurjective X d.toPseudoMetricSpace →
        @VanDeVelConvexity X d → False) : ¬ HasVanDeVelConvexity X := by
  rintro ⟨d, ht, ⟨C⟩⟩
  have hE' := (@epsilonSurjective_metric_iff X m compactX d ht).mp hE
  have hc : @CompactSpace X d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := ht.symm ▸ compactX
  have ha : @IsMetricAR X d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := ht.symm ▸ hAR
  exact @obstruction d hc ha hE' C

universe u

theorem disproof_of_counterexample {X : Type u} [MetricSpace X] (ha : IsMetricAR X)
    (hl : IsLocallyMetricAR X) (h : ¬ HasVanDeVelConvexity X) :
    ¬ (type_of% @OMA.S_mo_409299.main.{u}) :=
  fun general ↦ h (general X ha hl)

end MO409299

end


section

namespace MO409299

open Set

variable {X E : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace E]

/-- A single ambient tolerance controls the composition with a neighborhood retraction
in a neighborhood of the entire embedded copy of a compact space. -/
theorem retraction_near_diagonal (e : X → E) (he : Continuous e)
    {U : Set E} (hU : IsOpen U) (hu : ∀ x, e x ∈ U)
    (R : U → X) (hR : Continuous R) (hfix : ∀ x, R ⟨e x, hu x⟩ = x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ α > 0, ∀ (x : X) (y : E), dist y (e x) < α →
      ∃ hy : y ∈ U, dist (R ⟨y, hy⟩) x < ε := by
  let graph : X → X × E := fun x ↦ (x, e x)
  let includePoint : X × U → X × E := Prod.map id Subtype.val
  let V := {z : X × U | dist (R z.2) z.1 < ε}
  have hV : IsOpen V := isOpen_lt ((hR.comp continuous_snd).dist continuous_fst) continuous_const
  have hW : IsOpen (includePoint '' V) := (IsOpenMap.id.prodMap hU.isOpenMap_subtype_val) _ hV
  have hsubs : range graph ⊆ includePoint '' V := by
    rintro _ ⟨x, rfl⟩
    refine ⟨(x, ⟨e x, hu x⟩), ?_, rfl⟩
    change dist (R ⟨e x, hu x⟩) x < ε
    simpa only [hfix, dist_self] using hε
  have hcompact : IsCompact (range graph) := isCompact_range (continuous_id.prodMk he)
  obtain ⟨α, hα, hthick⟩ := hcompact.exists_cthickening_subset_open hW hsubs
  refine ⟨α, hα, ?_⟩
  intro x y hxy
  have hdist : dist (x, y) (graph x) ≤ α := by
    simpa [graph, Prod.dist_eq] using hxy.le
  obtain ⟨⟨x', z⟩, hz, hpair⟩ :=
    hthick (Metric.mem_cthickening_of_dist_le _ _ _ _ (mem_range_self x) hdist)
  change (x', (z : E)) = (x, y) at hpair
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
  exact ⟨z.property, hz⟩

omit [CompactSpace X] in
/-- A whole ambient thickening of the embedded compact subset avoids a chosen
point after retraction. Its allowable radius can depend on the compact subset. -/
theorem retraction_avoids_compact (e : X → E) (he : Continuous e)
    {U : Set E} (hU : IsOpen U) (hu : ∀ x, e x ∈ U)
    (R : U → X) (hR : Continuous R) (hfix : ∀ x, R ⟨e x, hu x⟩ = x)
    (A : Set X) (hA : IsCompact A) (p : X) (hp : p ∉ A) :
    ∃ η > 0, ∀ (y : E) (hy : y ∈ U), y ∈ Metric.thickening η (e '' A) → R ⟨y, hy⟩ ≠ p := by
  let V := R ⁻¹' ({p} : Set X)ᶜ
  have hV : IsOpen V := isClosed_singleton.isOpen_compl.preimage hR
  have hW : IsOpen (Subtype.val '' V : Set E) := hU.isOpenMap_subtype_val _ hV
  have hsubs : e '' A ⊆ Subtype.val '' V := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨⟨e x, hu x⟩, ?_, rfl⟩
    change R ⟨e x, hu x⟩ ≠ p
    rw [hfix]
    rintro rfl
    exact hp hx
  obtain ⟨η, hη, hthick⟩ := (hA.image he).exists_thickening_subset_open hW hsubs
  refine ⟨η, hη, ?_⟩
  intro y hy h
  obtain ⟨z, hz, rfl⟩ := hthick h
  exact hz

/-- Ambient approximants near the identity and near a proper compact set retract
to nonsurjective near-identity self-maps. The first tolerance precedes the choice of
the compact set, while the second is chosen afterwards. -/
theorem approximation_retraction (e : X → E) (he : Continuous e)
    {U : Set E} (hU : IsOpen U) (hu : ∀ x, e x ∈ U)
    (R : U → X) (hR : Continuous R) (hfix : ∀ x, R ⟨e x, hu x⟩ = x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ α > 0, ∀ A : Set X, IsCompact A → A ≠ univ → ∃ η > 0, ∀ q : X → E, Continuous q →
      (∀ x, dist (q x) (e x) < α) → (∀ x, q x ∈ Metric.thickening η (e '' A)) →
      ∃ f : X → X, Continuous f ∧ (∀ x, dist (f x) x < ε) ∧ ¬ Function.Surjective f := by
  obtain ⟨α, hα, hcontrol⟩ := retraction_near_diagonal e he hU hu R hR hfix hε
  refine ⟨α, hα, ?_⟩
  intro A hA hproper
  obtain ⟨p, hp⟩ := (ne_univ_iff_exists_notMem A).mp hproper
  obtain ⟨η, hη, homit⟩ := retraction_avoids_compact e he hU hu R hR hfix A hA p hp
  refine ⟨η, hη, ?_⟩
  intro q hq hnear hthin
  have hpoint (x : X) := hcontrol x (q x) (hnear x)
  let g : X → U := fun x ↦ ⟨q x, (hpoint x).choose⟩
  refine ⟨R ∘ g, hR.comp (hq.subtype_mk _), fun x ↦ (hpoint x).choose_spec, ?_⟩
  intro hsur
  obtain ⟨x, hx⟩ := hsur p
  exact homit (q x) (g x).property (hthin x) hx

/-- Global retractions give the same conclusion in an arbitrary metric ambient
space, including the Banach space of continuous real functions. -/
theorem approximation_retraction_global (e : X → E) (he : Continuous e)
    (R : E → X) (hR : Continuous R) (hfix : Function.LeftInverse R e)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ α > 0, ∀ A : Set X, IsCompact A → A ≠ univ → ∃ η > 0, ∀ q : X → E, Continuous q →
      (∀ x, dist (q x) (e x) < α) → (∀ x, q x ∈ Metric.thickening η (e '' A)) →
      ∃ f : X → X, Continuous f ∧ (∀ x, dist (f x) x < ε) ∧ ¬ Function.Surjective f :=
  approximation_retraction e he isOpen_univ (fun _ ↦ mem_univ _) (fun x ↦ R x.val)
    (hR.comp continuous_subtype_val) hfix hε

end MO409299

end


section

namespace OMA.S_mo_409299

open Set Topology

variable {X ι : Type*}

/-- The intersection of the members indexed by a finite face. -/
def faceMeet (U : ι → Set X) (s : Finset ι) : Set X := ⋂ i ∈ s, U i

/-- The nerve traced on A. Using a precomplex allows different traces to
have different active vertices in their common indexing set. -/
def coverNerve (U : ι → Set X) (A : Set X) : PreAbstractSimplicialComplex ι where
  faces := {s | s.Nonempty ∧ (A ∩ faceMeet U s).Nonempty}
  isRelLowerSet_faces := by
    rintro s ⟨hs, x, hx, hxs⟩
    refine ⟨hs, fun t hts ht ↦ ⟨ht, x, hx, ?_⟩⟩
    exact mem_iInter₂.mpr fun i hi ↦ mem_iInter₂.mp hxs i (hts hi)

theorem coverNerve_mono (U : ι → Set X) {A B : Set X} (h : A ⊆ B) :
    coverNerve U A ≤ coverNerve U B := by
  rintro s ⟨hs, x, hx, hxs⟩
  exact ⟨hs, x, h hx, hxs⟩

theorem coverNerve_union (U : ι → Set X) (A B : Set X) :
    coverNerve U (A ∪ B) = coverNerve U A ⊔ coverNerve U B := by
  apply le_antisymm
  · rintro s ⟨hs, x, hx, hxs⟩
    rcases hx with h | h
    · exact Or.inl ⟨hs, x, h, hxs⟩
    · exact Or.inr ⟨hs, x, h, hxs⟩
  · exact sup_le (coverNerve_mono U subset_union_left) (coverNerve_mono U subset_union_right)

namespace VanDeVelConvexity

variable [MetricSpace X] (C : VanDeVelConvexity X) (U : ι → Set X)

private theorem inter_convex {A B : Set X} (hA : A ∈ C.convexSets) (hB : B ∈ C.convexSets) :
    A ∩ B ∈ C.convexSets := by
  rw [← sInter_pair]
  apply C.sInter_mem
  intro D hD
  rcases Set.mem_insert_iff.mp hD with rfl | hD
  · exact hA
  · simpa [Set.mem_singleton_iff.mp hD] using hB

private theorem faceMeet_convex (hU : ∀ i, U i ∈ C.convexSets) (s : Finset ι) :
    faceMeet U s ∈ C.convexSets := by
  change (⋂ i ∈ (s : Set ι), U i) ∈ C.convexSets
  rw [← sInter_image]
  exact C.sInter_mem _ (by rintro _ ⟨i, _, rfl⟩; exact hU i)

/-- The nerve on the intersection of these two relatively closed pieces is
the simplicial intersection: every convex face meeting both pieces meets
their common boundary, by connectedness of convex sets. -/
theorem coverNerve_closed_split_inter (hU : ∀ i, U i ∈ C.convexSets) {A F G : Set X}
    (hA : A ∈ C.convexSets) (hF : IsClosed F) (hG : IsClosed G) (hcover : A ⊆ F ∪ G) :
    coverNerve U ((A ∩ F) ∩ (A ∩ G)) = coverNerve U (A ∩ F) ⊓ coverNerve U (A ∩ G) := by
  apply le_antisymm (le_inf (coverNerve_mono U inter_subset_left) (coverNerve_mono U inter_subset_right))
  rintro s ⟨⟨hs, x, hx, hxS⟩, ⟨_, y, hy, hyS⟩⟩
  have hconn := C.preconnected _ (C.inter_convex hA (C.faceMeet_convex U hU s))
  obtain ⟨z, hz, hzF, hzG⟩ := isPreconnected_closed_iff.mp hconn F G hF hG
    (inter_subset_left.trans hcover) ⟨x, ⟨hx.1, hxS⟩, hx.2⟩ ⟨y, ⟨hy.1, hyS⟩, hy.2⟩
  exact ⟨hs, z, ⟨⟨hz.1, hzF⟩, hz.1, hzG⟩, hz.2⟩

private theorem omitted_face {A H : Set X} {s : Finset ι} (ho : ∀ i, IsOpen (U i))
    (hsub : A ∩ faceMeet U s ⊆ H) :
    s ∉ (coverNerve U (A ∩ closure (A ∩ Hᶜ))).faces := by
  have hd : Disjoint (faceMeet U s) (A ∩ Hᶜ) :=
    Set.disjoint_left.mpr fun x hx hy ↦ hy.2 (hsub ⟨hy.1, hx⟩)
  have hsopen : IsOpen (faceMeet U s) := isOpen_biInter_finset fun i _ ↦ ho i
  rintro ⟨_, x, hx, hxS⟩
  exact Set.disjoint_left.mp (hd.closure_right hsopen) hxS hx.2

/-- The constructive split in the finite-nerve induction of Van de Vel,
Theorem 4.1. Distinct maximal faces give two convex pieces whose nerves
and intersection nerve all have strictly fewer faces for a finite cover. -/
theorem coverNerve_split_of_distinct_maximal (hU : ∀ i, U i ∈ C.convexSets)
    (ho : ∀ i, IsOpen (U i)) {A : Set X} (hA : A ∈ C.convexSets)
    {s t : Finset ι} (hs : s ∈ (coverNerve U A).faces) (ht : t ∈ (coverNerve U A).faces)
    (hsm : ∀ v ∈ (coverNerve U A).faces, s ⊆ v → v = s)
    (htm : ∀ v ∈ (coverNerve U A).faces, t ⊆ v → v = t) (hne : s ≠ t) :
    ∃ L R : Set X, L ∈ C.convexSets ∧ R ∈ C.convexSets ∧ L ∩ R ∈ C.convexSets ∧
      L ∪ R = A ∧ coverNerve U A = coverNerve U L ⊔ coverNerve U R ∧
      coverNerve U (L ∩ R) = coverNerve U L ⊓ coverNerve U R ∧
      coverNerve U L < coverNerve U A ∧ coverNerve U R < coverNerve U A ∧
      coverNerve U (L ∩ R) < coverNerve U A ∧ (L ∩ R).Nonempty := by
  classical
  have hd : Disjoint (A ∩ faceMeet U s) (A ∩ faceMeet U t) := by
    apply Set.disjoint_left.mpr
    intro x hxs hxt
    have hst : s ∪ t ∈ (coverNerve U A).faces := by
      refine ⟨hs.1.mono Finset.subset_union_left, x, hxs.1, mem_iInter₂.mpr ?_⟩
      intro i hi
      rcases Finset.mem_union.mp hi with hi | hi
      · exact mem_iInter₂.mp hxs.2 i hi
      · exact mem_iInter₂.mp hxt.2 i hi
    exact hne ((hsm _ hst Finset.subset_union_left).symm.trans (htm _ hst Finset.subset_union_right))
  obtain ⟨H, hH, hHc, hsH, htH⟩ := C.separate _ (C.inter_convex hA (C.faceMeet_convex U hU s))
    _ (C.inter_convex hA (C.faceMeet_convex U hU t)) hd
  let L := A ∩ closure (A ∩ H)
  let R := A ∩ closure (A ∩ Hᶜ)
  have hL := C.inter_convex hA (C.closure_mem (C.inter_convex hA hH))
  have hR := C.inter_convex hA (C.closure_mem (C.inter_convex hA hHc))
  have hcover : A ⊆ closure (A ∩ H) ∪ closure (A ∩ Hᶜ) := by
    intro x hx
    by_cases h : x ∈ H
    · exact Or.inl (subset_closure ⟨hx, h⟩)
    · exact Or.inr (subset_closure ⟨hx, h⟩)
  have hLR : L ∪ R = A := by
    apply (union_subset inter_subset_left inter_subset_left).antisymm
    intro x hx
    exact (hcover hx).imp (fun h ↦ ⟨hx, h⟩) (fun h ↦ ⟨hx, h⟩)
  have hsR : s ∉ (coverNerve U R).faces := omitted_face U ho hsH
  have htL : t ∉ (coverNerve U L).faces := by
    simpa only [compl_compl, L] using omitted_face U ho htH
  have hl : coverNerve U L < coverNerve U A :=
    lt_of_le_not_ge (coverNerve_mono U inter_subset_left) (fun h ↦ htL (h ht))
  have hr : coverNerve U R < coverNerve U A :=
    lt_of_le_not_ge (coverNerve_mono U inter_subset_left) (fun h ↦ hsR (h hs))
  refine ⟨L, R, hL, hR, C.inter_convex hL hR, hLR, ?_, ?_, hl, hr, ?_, ?_⟩
  · rw [← hLR]; exact coverNerve_union U L R
  · exact C.coverNerve_closed_split_inter U hU hA isClosed_closure isClosed_closure hcover
  · exact lt_of_le_of_lt (coverNerve_mono U inter_subset_left) hl
  · obtain ⟨x, hx, hxS⟩ := hs.2
    obtain ⟨y, hy, hyT⟩ := ht.2
    obtain ⟨z, hz, hzL, hzR⟩ := isPreconnected_closed_iff.mp (C.preconnected _ hA) _ _
      isClosed_closure isClosed_closure hcover ⟨x, hx, subset_closure ⟨hx, hsH ⟨hx, hxS⟩⟩⟩
      ⟨y, hy, subset_closure ⟨hy, htH ⟨hy, hyT⟩⟩⟩
    exact ⟨z, ⟨hz, hzL⟩, hz, hzR⟩

/-- Finite convex open cover nerves satisfy every property that holds for
nonempty simplices and is preserved when gluing two complexes with an
intersection having the same property. The induction decreases the actual
number of faces, and requires no hypothesis for the empty complex. -/
theorem finite_coverNerve_induction [Finite ι] (hU : ∀ i, U i ∈ C.convexSets)
    (ho : ∀ i, IsOpen (U i)) (P : PreAbstractSimplicialComplex ι → Prop)
    (simplex : ∀ K : PreAbstractSimplicialComplex ι,
      (∃ s ∈ K.faces, ∀ t ∈ K.faces, t ⊆ s) → P K)
    (glue : ∀ K L, P K → P L → P (K ⊓ L) → P (K ⊔ L))
    {A : Set X} (hA : A ∈ C.convexSets) (hne : A.Nonempty) (hcover : A ⊆ ⋃ i, U i) :
    P (coverNerve U A) := by
  classical
  let _ := Fintype.ofFinite ι
  generalize hn : (coverNerve U A).faces.ncard = n
  induction n using Nat.strong_induction_on generalizing A with
  | h n ih =>
    by_cases hall : ∃ s ∈ (coverNerve U A).faces, ∀ t ∈ (coverNerve U A).faces, t ⊆ s
    · exact simplex _ hall
    obtain ⟨x, hx⟩ := hne
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hx)
    have hone : {i} ∈ (coverNerve U A).faces :=
      ⟨Finset.singleton_nonempty i, x, hx, by simpa [faceMeet] using hi⟩
    have hfin := Set.toFinite (coverNerve U A).faces
    obtain ⟨s, _, hsm⟩ := hfin.exists_le_maximal hone
    have hout : ∃ v ∈ (coverNerve U A).faces, ¬ v ⊆ s := by
      by_contra! h
      exact hall ⟨s, hsm.1, h⟩
    obtain ⟨v, hv, hvs⟩ := hout
    obtain ⟨t, hvt, htm⟩ := hfin.exists_le_maximal hv
    have hst : s ≠ t := by rintro rfl; exact hvs hvt
    obtain ⟨L, R, hL, hR, hI, hun, hsup, hinf, hltL, hltR, hltI, hneI⟩ :=
      C.coverNerve_split_of_distinct_maximal U hU ho hA hsm.1 htm.1
        (fun _ hz hle ↦ (hsm.2 hz hle).antisymm hle)
        (fun _ hz hle ↦ (htm.2 hz hle).antisymm hle) hst
    have hsubL : L ⊆ A := hun ▸ subset_union_left
    have hsubR : R ⊆ A := hun ▸ subset_union_right
    have smaller (B : Set X) (hB : B ∈ C.convexSets) (hBne : B.Nonempty) (hBA : B ⊆ A)
        (hBlt : coverNerve U B < coverNerve U A) : P (coverNerve U B) := by
      exact ih _ (hn ▸ Set.ncard_lt_ncard (show (coverNerve U B).faces ⊂ _ from hBlt) hfin)
        hB hBne (hBA.trans hcover) rfl
    rw [hsup]
    apply glue _ _ (smaller L hL (hneI.mono inter_subset_left) hsubL hltL)
      (smaller R hR (hneI.mono inter_subset_right) hsubR hltR)
    rw [← hinf]
    exact smaller _ hI hneI (inter_subset_left.trans hsubL) hltI

end VanDeVelConvexity
end OMA.S_mo_409299

end


section

namespace OMA.S_mo_409299

open Set Metric Topology

/-- The extension property for maps of closed subsets of Y into S, written
in ambient coordinates to permit closed-piece pasting. -/
def ExtendsClosed (Y : Type*) [TopologicalSpace Y] {E : Type*} [TopologicalSpace E]
    (S : Set E) : Prop :=
  ∀ (D : Set Y), IsClosed D → ∀ f : Y → E, ContinuousOn f D → MapsTo f D S →
    ∃ g : Y → E, Continuous g ∧ (∀ y, g y ∈ S) ∧ EqOn g f D

private theorem closed_paste {Y E : Type*} [TopologicalSpace Y] [TopologicalSpace E]
    {S T : Set Y} (hS : IsClosed S) (hT : IsClosed T) {f g : Y → E}
    (hf : ContinuousOn f S) (hg : ContinuousOn g T) (hfg : EqOn f g (S ∩ T)) :
    ∃ k : Y → E, ContinuousOn k (S ∪ T) ∧ EqOn k f S ∧ EqOn k g T := by
  classical
  let k := S.piecewise f g
  have hkS : EqOn k f S := fun y hy ↦ by simp [k, hy]
  have hkT : EqOn k g T := by
    intro y hy
    by_cases hs : y ∈ S
    · exact (hkS hs).trans (hfg ⟨hs, hy⟩)
    · simp [k, hs]
  exact ⟨k, (hf.congr hkS).union_of_isClosed (hg.congr hkT) hS hT, hkS, hkT⟩

/-- Closed-union theorem for metric-domain absolute extensors. The equal-distance
wall separates the two inverse images even when either of them is empty. -/
theorem ExtendsClosed.union {Y E : Type*} [MetricSpace Y] [TopologicalSpace E]
    {A B : Set E} (hA : IsClosed A) (hB : IsClosed B)
    (eA : ExtendsClosed Y A) (eB : ExtendsClosed Y B) (eI : ExtendsClosed Y (A ∩ B)) :
    ExtendsClosed Y (A ∪ B) := by
  intro D hD f hf hm
  let S := D ∩ f ⁻¹' A
  let T := D ∩ f ⁻¹' B
  have hS : IsClosed S := hD.inter_preimage_val_iff.mp (hA.preimage hf.domRestrict)
  have hT : IsClosed T := hD.inter_preimage_val_iff.mp (hB.preimage hf.domRestrict)
  let P : Set Y := {y | infEDist y S ≤ infEDist y T}
  let Q : Set Y := {y | infEDist y T ≤ infEDist y S}
  have hP : IsClosed P := isClosed_le continuous_infEDist continuous_infEDist
  have hQ : IsClosed Q := isClosed_le continuous_infEDist continuous_infEDist
  have hPQ : P ∪ Q = univ := eq_univ_of_forall fun y ↦ le_total (infEDist y S) (infEDist y T)
  have leftMap : MapsTo f (D ∩ P) A := by
    intro y hy
    rcases hm hy.1 with h | h
    · exact h
    · have ht : y ∈ T := ⟨hy.1, h⟩
      have hs := (mem_iff_infEDist_zero_of_closed hS).mpr
        (le_antisymm (hy.2.trans_eq (infEDist_zero_of_mem ht)) bot_le)
      exact hs.2
  have rightMap : MapsTo f (D ∩ Q) B := by
    intro y hy
    rcases hm hy.1 with h | h
    · have hs : y ∈ S := ⟨hy.1, h⟩
      have ht := (mem_iff_infEDist_zero_of_closed hT).mpr
        (le_antisymm (hy.2.trans_eq (infEDist_zero_of_mem hs)) bot_le)
      exact ht.2
    · exact h
  let W := P ∩ Q
  have hW : IsClosed W := hP.inter hQ
  obtain ⟨w, hw, hwI, hwfix⟩ := eI (D ∩ W) (hD.inter hW) f (hf.mono inter_subset_left)
    (fun y hy ↦ ⟨leftMap ⟨hy.1, hy.2.1⟩, rightMap ⟨hy.1, hy.2.2⟩⟩)
  have side (V : Set Y) (C : Set E) (hV : IsClosed V) (eC : ExtendsClosed Y C)
      (hVC : MapsTo f (D ∩ V) C) (hwC : ∀ y, w y ∈ C) :
      ∃ g : Y → E, Continuous g ∧ (∀ y, g y ∈ C) ∧ EqOn g f (D ∩ V) ∧ EqOn g w W := by
    obtain ⟨q, hq, hqD, hqW⟩ := closed_paste (hD.inter hV) hW (hf.mono inter_subset_left)
      hw.continuousOn (fun y hy ↦ (hwfix ⟨hy.1.1, hy.2⟩).symm)
    have hqC : MapsTo q ((D ∩ V) ∪ W) C := by
      intro y hy
      rcases hy with hd | hh
      · rw [hqD hd]; exact hVC hd
      · rw [hqW hh]; exact hwC y
    obtain ⟨g, hg, hgC, hgq⟩ := eC _ ((hD.inter hV).union hW) q hq hqC
    exact ⟨g, hg, hgC, (hgq.mono subset_union_left).trans hqD, (hgq.mono subset_union_right).trans hqW⟩
  obtain ⟨a, ha, haA, haf, haw⟩ := side P A hP eA leftMap (fun y ↦ (hwI y).1)
  obtain ⟨b, hb, hbB, hbf, hbw⟩ := side Q B hQ eB rightMap (fun y ↦ (hwI y).2)
  obtain ⟨g, hg, hga, hgb⟩ := closed_paste hP hQ ha.continuousOn hb.continuousOn (haw.trans hbw.symm)
  rw [hPQ, continuousOn_univ] at hg
  have hmem (y : Y) : y ∈ P ∪ Q := hPQ.symm ▸ mem_univ y
  refine ⟨g, hg, fun y ↦ ?_, fun y hy ↦ ?_⟩
  · rcases hmem y with h | h
    · rw [hga h]; exact Or.inl (haA y)
    · rw [hgb h]; exact Or.inr (hbB y)
  · rcases hmem y with h | h
    · exact (hga h).trans (haf ⟨hy, h⟩)
    · exact (hgb h).trans (hbf ⟨hy, h⟩)

end OMA.S_mo_409299

end


section

namespace OMA.S_mo_409299

open Set Topology
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- Barycentric coordinates of a point supported on one simplex. -/
def faceSimplex (s : Finset ι) : Set (ι → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧ ∀ i ∉ s, x i = 0}

/-- Realization inside the standard simplex on the common finite vertex set. -/
def realized (K : PreAbstractSimplicialComplex ι) : Set (ι → ℝ) :=
  ⋃ s ∈ K.faces, faceSimplex s

lemma mem_realized {K : PreAbstractSimplicialComplex ι} {x : ι → ℝ} :
    x ∈ realized K ↔ ∃ s ∈ K.faces, x ∈ faceSimplex s := by simp [realized]

lemma faceSimplex_mono {s t : Finset ι} (h : s ⊆ t) : faceSimplex s ⊆ faceSimplex t :=
  fun _ hx ↦ ⟨hx.1, hx.2.1, fun i hi ↦ hx.2.2 i (fun his ↦ hi (h his))⟩

lemma isClosed_faceSimplex (s : Finset ι) : IsClosed (faceSimplex s) := by
  have hpos : IsClosed {x : ι → ℝ | ∀ i, 0 ≤ x i} := by
    simpa only [ofPred_forall] using isClosed_iInter (fun i : ι ↦
      isClosed_le (continuous_const : Continuous fun _ : ι → ℝ ↦ (0 : ℝ)) (continuous_apply i))
  have hsum : IsClosed {x : ι → ℝ | ∑ i, x i = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  have hz : IsClosed {x : ι → ℝ | ∀ i ∉ s, x i = 0} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦ isClosed_eq (continuous_apply i) continuous_const
  exact hpos.inter (hsum.inter hz)

lemma isClosed_realized (K : PreAbstractSimplicialComplex ι) : IsClosed (realized K) :=
  K.faces.toFinite.isClosed_biUnion fun s _ ↦ isClosed_faceSimplex s

lemma realized_sup (K L : PreAbstractSimplicialComplex ι) :
    realized (K ⊔ L) = realized K ∪ realized L := by
  ext x
  simp only [mem_union, mem_realized]
  change (∃ s, (s ∈ K.faces ∨ s ∈ L.faces) ∧ _) ↔ _
  aesop

lemma realized_inf (K L : PreAbstractSimplicialComplex ι) :
    realized (K ⊓ L) = realized K ∩ realized L := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨s, hs, hxs⟩ := mem_realized.mp hx
    exact ⟨mem_realized.mpr ⟨s, hs.1, hxs⟩, mem_realized.mpr ⟨s, hs.2, hxs⟩⟩
  · rintro ⟨hk, hl⟩
    obtain ⟨s, hs, hxs⟩ := mem_realized.mp hk
    obtain ⟨t, ht, hxt⟩ := mem_realized.mp hl
    have hst : x ∈ faceSimplex (s ∩ t) := by
      refine ⟨hxs.1, hxs.2.1, fun i hi ↦ ?_⟩
      by_cases his : i ∈ s
      · exact hxt.2.2 i (fun hit ↦ hi (Finset.mem_inter.mpr ⟨his, hit⟩))
      · exact hxs.2.2 i his
    have hne : (s ∩ t).Nonempty := by
      by_contra! he
      have hall : ∀ i, x i = 0 := fun i ↦ hst.2.2 i (by simp [he])
      simpa [hall] using hst.2.1
    exact mem_realized.mpr ⟨s ∩ t, ⟨(K.isRelLowerSet_faces hs).2 Finset.inter_subset_left hne,
      (L.isRelLowerSet_faces ht).2 Finset.inter_subset_right hne⟩, hst⟩

lemma realized_of_greatest {K : PreAbstractSimplicialComplex ι} {s : Finset ι}
    (hs : s ∈ K.faces) (hmax : ∀ t ∈ K.faces, t ⊆ s) : realized K = faceSimplex s := by
  ext x
  rw [mem_realized]
  exact ⟨fun ⟨t, ht, hxt⟩ ↦ faceSimplex_mono (hmax t ht) hxt, fun hx ↦ ⟨s, hs, hx⟩⟩

/-- A coordinate projection to a nonempty face. Nonnegative coordinates are
normalized when their mass exceeds one, and the deficit otherwise goes to a vertex. -/
lemma faceSimplex_retract {s : Finset ι} (hs : s.Nonempty) :
    ∃ r : (ι → ℝ) → (ι → ℝ), Continuous r ∧ (∀ x, r x ∈ faceSimplex s) ∧
      EqOn r id (faceSimplex s) := by
  classical
  obtain ⟨v, hv⟩ := hs
  let w (x : ι → ℝ) (i : ι) := if i ∈ s then max (x i) 0 else 0
  let m (x : ι → ℝ) := ∑ i, w x i
  let r (x : ι → ℝ) (i : ι) :=
    (w x i + (if i = v then max (1 - m x) 0 else 0)) / max (m x) 1
  have hw (i : ι) : Continuous (fun x ↦ w x i) := by
    by_cases hi : i ∈ s <;> simp [w, hi] <;> fun_prop
  have hm : Continuous m := continuous_finsetSum _ fun i _ ↦ hw i
  have hden (x : ι → ℝ) : 0 < max (m x) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨r, continuous_pi fun i ↦ ?_, fun x ↦ ?_, fun x hx ↦ ?_⟩
  · have hnum : Continuous (fun x ↦ if i = v then max (1 - m x) 0 else 0) := by
      by_cases hi : i = v <;> simp [hi] <;> fun_prop
    exact ((hw i).add hnum).div (hm.max continuous_const) fun x ↦ (hden x).ne'
  · refine ⟨fun i ↦ ?_, ?_, fun i hi ↦ ?_⟩
    · have hw0 : 0 ≤ w x i := by dsimp [w]; split <;> simp
      apply div_nonneg _ (hden x).le
      exact add_nonneg hw0 (by split <;> simp)
    · change (∑ i, (w x i + (if i = v then max (1 - m x) 0 else 0)) / max (m x) 1) = 1
      rw [← Finset.sum_div, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
      change (m x + max (1-m x) 0) / max (m x) 1 = 1
      apply (div_eq_one_iff_eq (hden x).ne').mpr
      rcases le_total (m x) 1 with h | h
      · rw [max_eq_right h, max_eq_left (sub_nonneg.mpr h)]; ring
      · rw [max_eq_left h, max_eq_right (sub_nonpos.mpr h)]; ring
    · have hv' : i ≠ v := fun h ↦ hi (h ▸ hv)
      simp [r, w, hi, hv']
  · have hwx (i : ι) : w x i = x i := by
      by_cases hi : i ∈ s
      · simp [w, hi, max_eq_left (hx.1 i)]
      · simp [w, hi, hx.2.2 i hi]
    have hmx : m x = 1 := by simpa only [m, hwx] using hx.2.1
    funext i
    simp [r, hwx, hmx]

lemma extendsClosed_faceSimplex (Y : Type*) [MetricSpace Y] {s : Finset ι}
    (hs : s.Nonempty) : ExtendsClosed Y (faceSimplex s) := by
  intro D hD f hf hmap
  obtain ⟨r, hr, hrS, hrfix⟩ := faceSimplex_retract hs
  let fD : C(D, ι → ℝ) := ⟨D.domRestrict f, hf.domRestrict⟩
  obtain ⟨g, hg⟩ := fD.exists_restrict_eq hD
  refine ⟨r ∘ g, hr.comp g.continuous, fun y ↦ hrS _, fun y hy ↦ ?_⟩
  have he : g y = f y := congrArg (fun k : C(D, ι → ℝ) ↦ k ⟨y, hy⟩) hg
  exact (congrArg r he).trans (hrfix (hmap hy))

variable {X : Type*} [MetricSpace X]

theorem VanDeVelConvexity.extendsClosed_realized_nerve (C : VanDeVelConvexity X)
    (U : ι → Set X) (hU : ∀ i, U i ∈ C.convexSets) (ho : ∀ i, IsOpen (U i))
    {A : Set X} (hA : A ∈ C.convexSets) (hne : A.Nonempty) (hcover : A ⊆ ⋃ i, U i)
    (Y : Type*) [MetricSpace Y] : ExtendsClosed Y (realized (coverNerve U A)) := by
  apply C.finite_coverNerve_induction U hU ho (fun K ↦ ExtendsClosed Y (realized K)) _ _ hA hne hcover
  · rintro K ⟨s, hs, hmax⟩
    rw [realized_of_greatest hs hmax]
    exact extendsClosed_faceSimplex Y (K.isRelLowerSet_faces hs).1
  · intro K L hK hL hI
    rw [realized_inf] at hI
    rw [realized_sup]
    exact ExtendsClosed.union (isClosed_realized K) (isClosed_realized L) hK hL hI

/-- The geometric realization of the nerve of a finite open convex cover on a
nonempty convex set is contractible (finite case of Van de Vel, Theorem 4.1). -/
theorem VanDeVelConvexity.contractible_realized_nerve (C : VanDeVelConvexity X)
    (U : ι → Set X) (hU : ∀ i, U i ∈ C.convexSets) (ho : ∀ i, IsOpen (U i))
    {A : Set X} (hA : A ∈ C.convexSets) (hne : A.Nonempty) (hcover : A ⊆ ⋃ i, U i) :
    ContractibleSpace (realized (coverNerve U A)) := by
  let S := realized (coverNerve U A)
  have ext := C.extendsClosed_realized_nerve U hU ho hA hne hcover (ι → ℝ)
  obtain ⟨r, hr, hS, hfix⟩ := ext S (isClosed_realized _) id continuous_id.continuousOn (fun _ hx ↦ hx)
  apply (contractible_iff_id_nullhomotopic _).mpr
  refine ⟨⟨r 0, hS 0⟩, ⟨{ toFun := fun p ↦ ⟨r ((1 - (p.1 : ℝ)) • p.2.val), hS _⟩
                          continuous_toFun := ?_
                          map_zero_left := ?_
                          map_one_left := ?_ }⟩⟩
  · apply Continuous.subtype_mk
    exact hr.comp ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp continuous_snd))
  · intro x
    apply Subtype.ext
    simpa using hfix x.property
  · intro x
    apply Subtype.ext
    simp

end OMA.S_mo_409299

end


section

namespace OMA.S_mo_409299

open Set Metric
open scoped BigOperators

variable {X ι κ E : Type*} [Fintype ι]

lemma realized_mono {K L : PreAbstractSimplicialComplex ι} (h : K ≤ L) :
    realized K ⊆ realized L := fun _ hx ↦ by
  obtain ⟨s, hs, hw⟩ := mem_realized.mp hx
  exact mem_realized.mpr ⟨s, h hs, hw⟩

/-- The restricted nerve for the fine cover V above a finite coarse intersection. -/
def restrictedNerveCarrier (V : ι → Set X) (U : κ → Set X) (A : Set X) (F : Finset κ) :
    Set (ι → ℝ) := realized (coverNerve V (A ∩ faceMeet U F))

lemma restrictedNerveCarrier_antitone (V : ι → Set X) (U : κ → Set X) (A : Set X) :
    Antitone (restrictedNerveCarrier V U A) := by
  intro F G h
  apply realized_mono (coverNerve_mono _ _)
  rintro x ⟨hx, hxG⟩
  exact ⟨hx, mem_iInter₂.mpr fun i hi ↦ mem_iInter₂.mp hxG i (h hi)⟩

variable [MetricSpace X]

lemma VanDeVelConvexity.extendsClosed_restrictedNerveCarrier (C : VanDeVelConvexity X)
    (V : ι → Set X) (U : κ → Set X) (hV : ∀ i, V i ∈ C.convexSets)
    (ho : ∀ i, IsOpen (V i)) (hU : ∀ i, U i ∈ C.convexSets) {A : Set X}
    (hA : A ∈ C.convexSets) (hcover : A ⊆ ⋃ i, V i) (F : Finset κ)
    (hne : (A ∩ faceMeet U F).Nonempty) (Y : Type*) [MetricSpace Y] :
    ExtendsClosed Y (restrictedNerveCarrier V U A F) := by
  have hf : faceMeet U F ∈ C.convexSets := by
    change (⋂ i ∈ (F : Set κ), U i) ∈ C.convexSets
    rw [← sInter_image]
    exact C.sInter_mem _ (by rintro _ ⟨i, _, rfl⟩; exact hU i)
  have hi : A ∩ faceMeet U F ∈ C.convexSets := by
    rw [← sInter_pair]
    apply C.sInter_mem
    intro B hB
    rcases mem_insert_iff.mp hB with rfl | hB
    · exact hA
    · exact (mem_singleton_iff.mp hB).symm ▸ hf
  exact C.extendsClosed_realized_nerve V hV ho hi hne (inter_subset_left.trans hcover) Y

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The affine map determined by the chosen images of the vertices. -/
def affineNerveMap (v : ι → E) (z : ι → ℝ) : E := ∑ i, z i • v i

lemma continuous_affineNerveMap (v : ι → E) : Continuous (affineNerveMap v) :=
  continuous_finsetSum _ fun i _ ↦ (continuous_apply i).smul continuous_const

omit [MetricSpace X] in
/-- A simplex has a single witness in A, common to every vertex. If the
chosen vertex images are all close to e on their respective cover elements,
the entire affine simplex stays in one ball about the witness image. -/
theorem affineNerveMap_near_witness (e : X → E) (v : ι → E) (V : ι → Set X)
    {A : Set X} {r : ℝ} (hV : ∀ i, ∀ a ∈ V i, dist (v i) (e a) < r)
    {z : ι → ℝ} (hz : z ∈ realized (coverNerve V A)) :
    ∃ a ∈ A, dist (affineNerveMap v z) (e a) < r := by
  classical
  obtain ⟨s, hs, hzs⟩ := mem_realized.mp hz
  obtain ⟨a, ha, hmeet⟩ := hs.2
  have hs1 : ∑ i ∈ s, z i = 1 := by
    rw [Finset.sum_subset (Finset.subset_univ s) (fun i _ hi ↦ hzs.2.2 i hi)]
    exact hzs.2.1
  have hmem : (∑ i ∈ s, z i • v i) ∈ ball (e a) r :=
    (convex_ball (e a) r).sum_mem (fun i _ ↦ hzs.1 i) hs1
      (fun i hi ↦ hV i a (mem_iInter₂.mp hmeet i hi))
  have heq : (∑ i ∈ s, z i • v i) = affineNerveMap v z := by
    apply Finset.sum_subset (Finset.subset_univ s)
    intro i _ hi
    simp [hzs.2.2 i hi]
  exact ⟨a, ha, heq ▸ hmem⟩

end OMA.S_mo_409299

end


section

namespace OMA.S_mo_409299

open Set

/-- A map obeys the target restrictions for all intersections of a finite
family of closed source sets. -/
def CarriedOn {ι X E : Type*} (I : Finset ι) (P : ι → Set X) (K : Finset ι → Set E)
    (D : Set X) (f : X → E) : Prop :=
  ∀ x ∈ D, ∀ s : Finset ι, s ⊆ I → (∀ j ∈ s, x ∈ P j) → f x ∈ K s

/-- Extend prescribed values on D to R. On the new closed piece P i, first
solve the smaller problem with the extra target restriction. Keeping those
values fixed, extend over the rest of R. -/
private theorem extend_carried_on {ι X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    (P : ι → Set X) (closedP : ∀ i, IsClosed (P i)) (I : Finset ι)
    (K : Finset ι → Set E) (anti : Antitone K)
    (R D : Set X) (closedR : IsClosed R) (closedD : IsClosed D) (sub : D ⊆ R)
    (ext : ∀ s : Finset ι, s ⊆ I → (∃ x ∈ R, ∀ j ∈ s, x ∈ P j) → ExtendsClosed X (K s))
    (f : X → E) (cont : ContinuousOn f D) (good : CarriedOn I P K D f) :
    ∃ g : X → E, ContinuousOn g R ∧ EqOn g f D ∧ CarriedOn I P K R g := by
  classical
  induction I using Finset.induction_on generalizing K R D f with
  | empty =>
    rcases R.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
    · exact ⟨f, continuousOn_empty f, fun _ _ => rfl, by simp [CarriedOn]⟩
    obtain ⟨g,hg,hm,hfix⟩ := ext ∅ (by simp) ⟨x,hx,by simp⟩ D closedD f cont
      (fun x hx => good x hx ∅ (by simp) (by simp))
    refine ⟨g, hg.continuousOn, hfix, ?_⟩
    intro x _ s hs _
    simpa [Finset.subset_empty.mp hs] using hm x
  | @insert i I hi ih =>
    let R₁ := R ∩ P i
    let D₁ := D ∩ P i
    let K₁ := fun s : Finset ι => K (insert i s)
    have anti₁ : Antitone K₁ := fun _ _ h => anti (Finset.insert_subset_insert _ h)
    have ext₁ : ∀ s : Finset ι, s ⊆ I → (∃ x ∈ R₁, ∀ j ∈ s, x ∈ P j) →
        ExtendsClosed X (K₁ s) := by
      rintro s hs ⟨x, ⟨hx, hxi⟩, hxs⟩
      exact ext _ (Finset.insert_subset_insert _ hs)
        ⟨x, hx, fun j hj => (Finset.mem_insert.mp hj).elim (fun h => h ▸ hxi) (hxs j)⟩
    have good₁ : CarriedOn I P K₁ D₁ f := by
      intro x hx s hs hxs
      apply good x hx.1 _ (Finset.insert_subset_insert _ hs)
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hh
      · exact hx.2
      · exact hxs j hh
    obtain ⟨u, hu, ufix, ucar⟩ := ih K₁ anti₁ R₁ D₁ (closedR.inter (closedP i))
      (closedD.inter (closedP i)) (fun _ h => ⟨sub h.1,h.2⟩) ext₁ f (cont.mono inter_subset_left) good₁
    let glued := R₁.piecewise u f
    have onR₁ : EqOn glued u R₁ := fun x hx => by simp [glued, hx]
    have onD : EqOn glued f D := by
      intro x hx
      by_cases hR : x ∈ R₁
      · exact (onR₁ hR).trans (ufix ⟨hx,hR.2⟩)
      · simp [glued, hR]
    have hR₁ : IsClosed R₁ := closedR.inter (closedP i)
    have hglu : ContinuousOn glued (D ∪ R₁) :=
      (cont.congr onD).union_of_isClosed (hu.congr onR₁) closedD hR₁
    have good₂ : CarriedOn I P K (D ∪ R₁) glued := by
      intro x hx s hs hp
      rcases hx with hx | hx
      · rw [onD hx]
        exact good x hx s (hs.trans (Finset.subset_insert _ _)) hp
      · rw [onR₁ hx]
        exact anti (Finset.subset_insert i s) (ucar x hx s hs hp)
    obtain ⟨g, hg, gfix, gcar⟩ := ih K anti R (D ∪ R₁) closedR (closedD.union hR₁)
      (union_subset sub inter_subset_left)
      (fun s hs => ext s (hs.trans (Finset.subset_insert i I))) glued hglu good₂
    refine ⟨g, hg, (gfix.mono subset_union_left).trans onD, ?_⟩
    intro x hx s hs hxs
    by_cases his : i ∈ s
    · have hx₁ : x ∈ R₁ := ⟨hx, hxs i his⟩
      rw [gfix (Or.inr hx₁), onR₁ hx₁]
      have hsub : s.erase i ⊆ I := by
        intro j hj
        exact (Finset.mem_insert.mp (hs (Finset.mem_of_mem_erase hj))).resolve_left
          (Finset.ne_of_mem_erase hj)
      have hh := ucar x hx₁ (s.erase i) hsub (fun j hj => hxs j (Finset.mem_of_mem_erase hj))
      simpa [K₁, Finset.insert_erase his] using hh
    · exact gcar x hx s (fun j hj => (Finset.mem_insert.mp (hs hj)).resolve_left
        (fun hji => his (hji ▸ hj))) hxs

/-- A finite family of nested target carriers which extend maps from closed
subsets admits a compatible continuous map on the entire source. -/
theorem exists_carried_map {ι X E : Type*} [TopologicalSpace X] [TopologicalSpace E] [Nonempty E]
    (I : Finset ι) (P : ι → Set X) (K : Finset ι → Set E) (closedP : ∀ i, IsClosed (P i))
    (anti : Antitone K)
    (ext : ∀ s : Finset ι, s ⊆ I → (∃ x : X, ∀ j ∈ s, x ∈ P j) → ExtendsClosed X (K s)) :
    ∃ g : X → E, Continuous g ∧ ∀ x, ∀ s : Finset ι, s ⊆ I →
      (∀ j ∈ s, x ∈ P j) → g x ∈ K s := by
  classical
  obtain ⟨g, hg, _, hm⟩ := extend_carried_on P closedP I K anti univ ∅ isClosed_univ
    isClosed_empty (empty_subset _) (fun s hs h => ext s hs (by
      obtain ⟨x, _, hx⟩ := h
      exact ⟨x,hx⟩)) (fun _ => Classical.ofNonempty) (continuousOn_empty _) (by simp [CarriedOn])
  exact ⟨g, continuousOn_univ.mp hg, fun x => hm x (mem_univ x)⟩

end OMA.S_mo_409299

end


section

namespace OMA.S_mo_409299.VanDeVelConvexity

open Set Metric Topology

variable {X : Type*} [MetricSpace X] (C : VanDeVelConvexity X)

/-- Van de Vel's uniform open convex neighborhood lemma (Theorem 2.6, metric form).
The inner radius works simultaneously for every convex set. -/
theorem uniform_open_convex_neighborhood (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ A ∈ C.convexSets, ∃ O ∈ C.convexSets, IsOpen O ∧
      thickening δ A ⊆ O ∧ O ⊆ thickening ε A := by
  let r (n : ℕ) : ℝ := ε * (1 / 2 : ℝ)^n
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hradd (n : ℕ) : r (n+1) + r (n+1) = r n := by simp only [r, pow_succ]; ring
  choose δ hδ hc using fun n : ℕ ↦ C.compatible (r (n+1)) (hr _)
  refine ⟨δ 0, hδ 0, fun A hA ↦ ?_⟩
  let S : ℕ → Set X := Nat.rec A (fun n B ↦ hull C.convexSets (thickening (δ n) B))
  have hS (n : ℕ) : S n ∈ C.convexSets := by
    cases n with
    | zero => exact hA
    | succ n => exact C.hull_mem _
  have hinner (n : ℕ) : thickening (δ n) (S n) ⊆ S (n+1) := C.subset_hull _
  have hstep (n : ℕ) : S n ⊆ S (n+1) := (self_subset_thickening (hδ n) _).trans (hinner n)
  have hmono : Monotone S := monotone_nat_of_le_succ hstep
  have houter (n : ℕ) : thickening (r n) (S n) ⊆ thickening ε A := by
    induction n with
    | zero => simp [r, S]
    | succ n ih =>
      have h : S (n+1) ⊆ thickening (r (n+1)) (S n) := hc n _ (hS n)
      exact (thickening_subset_of_subset _ h).trans
        ((hradd n ▸ thickening_thickening_subset (r (n+1)) (r (n+1)) (S n)).trans ih)
  refine ⟨⋃ n, S n, ?_, ?_, (hinner 0).trans (subset_iUnion S 1), ?_⟩
  · rw [← sUnion_range]
    exact C.sUnion_mem _ (Set.range_subset_iff.mpr hS) hmono.directed_le.directedOn_range
  · apply Metric.isOpen_iff.mpr
    intro x hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    exact ⟨δ n, hδ n,
      (ball_subset_thickening hn _).trans ((hinner n).trans (subset_iUnion S (n+1)))⟩
  · exact iUnion_subset fun n ↦ (self_subset_thickening (hr _) _).trans (houter n)

/-- Uniform convex open covers of arbitrarily fine mesh, the covers used to start
Van de Vel's finite-dimensional selection construction. -/
theorem uniform_open_convex_cover (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∃ O : X → Set X, ∀ x, O x ∈ C.convexSets ∧ IsOpen (O x) ∧
      ball x δ ⊆ O x ∧ O x ⊆ ball x ε := by
  obtain ⟨δ, hδ, h⟩ := C.uniform_open_convex_neighborhood ε hε
  choose O hc ho hin hout using fun x ↦ h {x} (C.singleton_mem x)
  exact ⟨δ, hδ, O, fun x ↦ ⟨hc x, ho x, by simpa only [thickening_singleton] using hin x,
    by simpa only [thickening_singleton] using hout x⟩⟩

/-- Every convex subspace has connected open neighborhoods at every scale.
In particular, all two-point hulls are locally connected in their own topology. -/
theorem locallyConnected_convex {A : Set X} (hA : A ∈ C.convexSets) : LocallyConnectedSpace A := by
  apply locallyConnectedSpace_iff_subsets_isOpen_isConnected.mpr
  intro x V hV
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
  obtain ⟨δ, hδ, O, hO⟩ := C.uniform_open_convex_cover ε hε
  obtain ⟨hconv, hopen, hin, hout⟩ := hO x.val
  let W : Set A := Subtype.val ⁻¹' O x.val
  have hx : x ∈ W := hin (mem_ball_self hδ)
  refine ⟨W, fun z hz ↦ hball (hout hz), hopen.preimage continuous_subtype_val, hx,
    ⟨x, hx⟩, IsInducing.subtypeVal.isPreconnected_image.mp ?_⟩
  rw [show (Subtype.val : A → X) '' W = O x.val ∩ A by
    simp [W, Set.image_preimage_eq_inter_range]]
  apply C.preconnected
  rw [← Set.sInter_pair]
  apply C.sInter_mem
  intro B hB
  rcases Set.mem_insert_iff.mp hB with rfl | hB
  · exact hconv
  · simpa [Set.mem_singleton_iff.mp hB] using hA

/-- Every open cover of a compact metric convex space admits a convex open
refinement with a common positive inner radius. -/
theorem open_convex_refinement [CompactSpace X] {ι : Type*} (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : univ ⊆ ⋃ i, U i) :
    ∃ δ > 0, ∃ O : X → Set X, ∀ x, O x ∈ C.convexSets ∧ IsOpen (O x) ∧
      ball x δ ⊆ O x ∧ ∃ i, O x ⊆ U i := by
  obtain ⟨ε, hε, h⟩ := lebesgue_number_lemma_of_metric isCompact_univ hU hcover
  obtain ⟨δ, hδ, O, hO⟩ := C.uniform_open_convex_cover ε hε
  refine ⟨δ, hδ, O, fun x ↦ ?_⟩
  obtain ⟨i, hi⟩ := h x (mem_univ x)
  exact ⟨(hO x).1, (hO x).2.1, (hO x).2.2.1, i, (hO x).2.2.2.trans hi⟩

/-- Separated convex sets admit a half-space cut that leaves a uniform
neighborhood on either side. This is the initial screening step of Theorem 2.7. -/
theorem buffered_halfspace (ε : ℝ) (hε : 0 < ε) : ∃ δ > 0,
    ∀ A ∈ C.convexSets, ∀ B ∈ C.convexSets, Disjoint (thickening ε A) (thickening ε B) →
      ∃ H ∈ C.convexSets, Hᶜ ∈ C.convexSets ∧ thickening δ A ⊆ H ∧ thickening δ B ⊆ Hᶜ := by
  obtain ⟨δ, hδ, h⟩ := C.uniform_open_convex_neighborhood ε hε
  refine ⟨δ, hδ, fun A hA B hB hd ↦ ?_⟩
  obtain ⟨P, hP, _, hAP, hPA⟩ := h A hA
  obtain ⟨Q, hQ, _, hBQ, hQB⟩ := h B hB
  obtain ⟨H, hH, hHc, hPH, hQH⟩ := C.separate P hP Q hQ (hd.mono hPA hQB)
  exact ⟨H, hH, hHc, hAP.trans hPH, hBQ.trans hQH⟩

end OMA.S_mo_409299.VanDeVelConvexity

end


section

namespace OMA.S_mo_409299

open Set Metric Topology

variable {X : Type*} [MetricSpace X]

/-- Finite closed convex sets cover by their interiors. Each has a convex open
enlargement of controlled size and the same positive buffer works at all indices. -/
structure FiniteConvexCoverData (C : VanDeVelConvexity X) (ε : ℝ) where
  n : ℕ
  center : Fin n → X
  P : Fin n → Set X
  U : Fin n → Set X
  closed_P : ∀ i, IsClosed (P i)
  convex_P : ∀ i, P i ∈ C.convexSets
  open_U : ∀ i, IsOpen (U i)
  convex_U : ∀ i, U i ∈ C.convexSets
  cover_interiorP : ∀ x : X, ∃ i, x ∈ interior (P i)
  U_small : ∀ i, U i ⊆ ball (center i) ε
  δ : ℝ
  δ_pos : 0 < δ
  buffer : ∀ i, thickening δ (P i) ⊆ U i

namespace FiniteConvexCoverData

variable {C : VanDeVelConvexity X} {ε : ℝ} (D : FiniteConvexCoverData C ε)

theorem cover_P (x : X) : ∃ i, x ∈ D.P i := by
  obtain ⟨i, hi⟩ := D.cover_interiorP x
  exact ⟨i, interior_subset hi⟩

theorem P_subset_U (i : Fin D.n) : D.P i ⊆ D.U i :=
  (self_subset_thickening D.δ_pos _).trans (D.buffer i)

theorem P_small (i : Fin D.n) : D.P i ⊆ ball (D.center i) ε :=
  (D.P_subset_U i).trans (D.U_small i)

/-- A single point of A within the buffer distance of a witness works for
every index in the face simultaneously. -/
theorem persist (F : Finset (Fin D.n)) (hF : (faceMeet D.P F).Nonempty)
    (A : Set X) (hA : univ ⊆ thickening D.δ A) : (A ∩ faceMeet D.U F).Nonempty := by
  obtain ⟨x, hx⟩ := hF
  obtain ⟨a, ha, hxa⟩ := mem_thickening_iff.mp (hA (mem_univ x))
  refine ⟨a, ha, mem_iInter₂.mpr (fun i hi ↦ D.buffer i ?_)⟩
  exact mem_thickening_iff.mpr ⟨x, mem_iInter₂.mp hx i hi, (dist_comm a x) ▸ hxa⟩

end FiniteConvexCoverData

/-- Choose the inner closed sets by taking closures of a second open convex
cover inside balls of half the common inner radius of the first cover. -/
theorem VanDeVelConvexity.finiteConvexCoverData [CompactSpace X] (C : VanDeVelConvexity X)
    (ε : ℝ) (hε : 0 < ε) : Nonempty (FiniteConvexCoverData C ε) := by
  classical
  obtain ⟨ρ, hρ, U, hU⟩ := C.uniform_open_convex_cover ε hε
  obtain ⟨η, hη, V, hV⟩ := C.uniform_open_convex_cover (ρ / 2) (half_pos hρ)
  have hcov : univ ⊆ ⋃ x, V x := fun x _ ↦
    mem_iUnion.mpr ⟨x, (hV x).2.2.1 (mem_ball_self hη)⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover V (fun x ↦ (hV x).2.1) hcov
  let e := Fintype.equivFin ↥s
  let center : Fin (Fintype.card ↥s) → X := fun i ↦ (e.symm i).val
  refine ⟨{
    n := Fintype.card ↥s
    center := center
    P := fun i ↦ closure (V (center i))
    U := fun i ↦ U (center i)
    closed_P := fun _ ↦ isClosed_closure
    convex_P := fun i ↦ C.closure_mem (hV (center i)).1
    open_U := fun i ↦ (hU (center i)).2.1
    convex_U := fun i ↦ (hU (center i)).1
    cover_interiorP := ?_
    U_small := fun i ↦ (hU (center i)).2.2.2
    δ := ρ / 2
    δ_pos := half_pos hρ
    buffer := ?_ }⟩
  · intro x
    obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp (hs (mem_univ x))
    refine ⟨e ⟨c,hc⟩, ?_⟩
    have he : center (e ⟨c,hc⟩) = c := congrArg Subtype.val (e.symm_apply_apply _)
    rw [he]
    exact interior_maximal subset_closure (hV c).2.1 hxc
  · intro i y hy
    obtain ⟨x, hx, hyx⟩ := mem_thickening_iff.mp hy
    have hclosed := (closure_mono (hV (center i)).2.2.2).trans closure_ball_subset_closedBall
    have hxc : dist x (center i) ≤ ρ / 2 := mem_closedBall.mp (hclosed hx)
    apply (hU (center i)).2.2.1
    rw [mem_ball]
    linarith [dist_triangle y x (center i)]

end OMA.S_mo_409299

end


section

namespace OMA.S_mo_409299.VanDeVelConvexity

open Set Metric

/-- Two independent scales of approximation. Once the desired displacement α
is fixed, one Hausdorff tolerance δ works for every sufficiently dense convex
set A. The affine image can then be required to lie arbitrarily close to e(A).
The construction uses finite closed-cover extension and finite convex nerves. -/
theorem ambient_approximant {X E : Type*} [MetricSpace X] [CompactSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (C : VanDeVelConvexity X)
    (e : X → E) (he : Continuous e) (α : ℝ) (hα : 0 < α) :
    ∃ δ > 0, ∀ A ∈ C.convexSets, IsCompact A → univ ⊆ thickening δ A →
      ∀ η > 0, ∃ q : X → E, Continuous q ∧ (∀ x, dist (q x) (e x) < α) ∧
        (∀ x, q x ∈ thickening η (e '' A)) := by
  classical
  have huc := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous he)
  obtain ⟨c, hc, hce⟩ := huc (α / 4) (by positivity)
  obtain ⟨D⟩ := C.finiteConvexCoverData c hc
  refine ⟨D.δ, D.δ_pos, fun A hA _ hdense η hη ↦ ?_⟩
  let r := min η (α / 4)
  have hr : 0 < r := lt_min hη (by positivity)
  obtain ⟨b, hb, hbe⟩ := huc r hr
  obtain ⟨V⟩ := C.finiteConvexCoverData b hb
  let K := restrictedNerveCarrier V.U D.U A
  have hVcover : A ⊆ ⋃ j, V.U j := by
    intro x _
    obtain ⟨j, hj⟩ := V.cover_P x
    exact mem_iUnion.mpr ⟨j, V.P_subset_U j hj⟩
  have hExt (F : Finset (Fin D.n)) (_ : F ⊆ Finset.univ)
      (hh : ∃ x : X, ∀ j ∈ F, x ∈ D.P j) : ExtendsClosed X (K F) := by
    obtain ⟨x, hx⟩ := hh
    exact C.extendsClosed_restrictedNerveCarrier V.U D.U V.convex_U V.open_U D.convex_U hA
      hVcover F (D.persist F ⟨x, mem_iInter₂.mpr hx⟩ A hdense) X
  obtain ⟨g, hg, hcar⟩ := exists_carried_map Finset.univ D.P K D.closed_P
    (restrictedNerveCarrier_antitone V.U D.U A) hExt
  let v (j : Fin V.n) := e (V.center j)
  let q := affineNerveMap v ∘ g
  have hfsmall (j : Fin V.n) (a : X) (ha : a ∈ V.U j) : dist (v j) (e a) < r := by
    apply hbe
    rw [dist_comm]
    exact V.U_small j ha
  have witnesses (x : X) : ∃ a ∈ A, dist (q x) (e a) < r ∧ dist (e a) (e x) < α / 2 := by
    obtain ⟨i, hix⟩ := D.cover_P x
    have hcarx := hcar x {i} (Finset.subset_univ _) (by simpa using hix)
    obtain ⟨a, ⟨ha, haU⟩, hqa⟩ := affineNerveMap_near_witness e v V.U hfsmall hcarx
    have hai : a ∈ D.U i := mem_iInter₂.mp haU i (Finset.mem_singleton_self i)
    have hca := hce (D.U_small i hai)
    have hcx := hce (D.P_small i hix)
    refine ⟨a, ha, hqa, ?_⟩
    linarith [dist_triangle_right (e a) (e x) (e (D.center i))]
  refine ⟨q, (continuous_affineNerveMap v).comp hg, fun x ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨a, _, hqa, hax⟩ := witnesses x
    have hrα : r ≤ α / 4 := min_le_right _ _
    linarith [dist_triangle (q x) (e a) (e x)]
  · obtain ⟨a, ha, hqa, _⟩ := witnesses x
    exact mem_thickening_iff.mpr ⟨e a, mem_image_of_mem e ha, hqa.trans_le (min_le_left _ _)⟩

end OMA.S_mo_409299.VanDeVelConvexity

end


section

namespace MO409299

open Set OMA.S_mo_409299

/-- A single approximant gives a near-identity self-map omitting a point. The order of
the tolerances lets the omitted point depend on the proper convex set. -/
theorem contradicts_epsilonSurjective_of_convexity {X : Type*}
    [MetricSpace X] [CompactSpace X] [Nontrivial X]
    (hAR : IsMetricAR X) (hE : EpsilonSurjective X) (C : VanDeVelConvexity X) : False := by
  obtain ⟨ε, hε, heps⟩ := hE
  obtain ⟨e, R, he, hR, hfix⟩ := distanceFunctionRetraction hAR
  obtain ⟨α,hα,hretract⟩ := approximation_retraction_global e he R hR hfix hε
  obtain ⟨δ,hδ,happrox⟩ := C.ambient_approximant e he α hα
  obtain ⟨p,H,hH,hzero,hone⟩ := exists_contraction_of_metricAR hAR
  obtain ⟨A,hA,hcomp,hprop,hdense⟩ := exists_proper_dense_convex C p H hH hzero hone hδ
  obtain ⟨η,hη,hsep⟩ := hretract A hcomp hprop
  obtain ⟨q,hq,hqa,hqη⟩ := happrox A hA hcomp hdense η hη
  obtain ⟨f,hf,hnear,homit⟩ := hsep q hq hqa hqη
  exact homit (heps f hf hnear)

/-- No compatible metric can support the proposed convex structure on a compact
nontrivial metric AR with the ε-surjection property. -/
theorem no_convexity_of_epsilonSurjective {X : Type*} [m : MetricSpace X] [CompactSpace X]
    [Nontrivial X] (hAR : IsMetricAR X) (hE : EpsilonSurjective X) :
    ¬ HasVanDeVelConvexity X := by
  apply excludes_all_compatible_metrics hAR hE
  intro d
  dsimp only
  intro hc ha he C
  let _ : MetricSpace X := d
  let _ : CompactSpace X := hc
  exact contradicts_epsilonSurjective_of_convexity ha he C

end MO409299

end


section

namespace MO409299.FiveEdge

abbrev Vertex := Fin 19

/-- Subdivide each of the five polygon sides into three intervals. The first
three sides traverse the outer triangle positively and the last two negatively. -/
def outerVertex (n : ℕ) : Vertex :=
  ⟨if n % 15 < 9 then n % 3 else (3 - n % 3) % 3, by split <;> omega⟩

def innerVertex (n : ℕ) : Vertex := ⟨3 + n % 15, by omega⟩

/-- Each sector has a triangle to the center and a quadrilateral in the collar,
split along the diagonal from the first inner vertex to the second outer vertex. -/
def triangle (i : Fin 45) : Finset Vertex :=
  let n := i.val / 3
  match i.val % 3 with
  | 0 => {18, innerVertex n, innerVertex (n + 1)}
  | 1 => {innerVertex n, innerVertex (n + 1), outerVertex (n + 1)}
  | _ => {innerVertex n, outerVertex n, outerVertex (n + 1)}

def triangles : Finset (Finset Vertex) := Finset.univ.image triangle

theorem triangles_card : triangles.card = 45 := by decide
theorem triangle_card : ∀ i, (triangle i).card = 3 := by decide

theorem every_vertex_occurs : ∀ v : Vertex, ∃ i : Fin 45, v ∈ triangle i := by decide

/-- The actual downward-closed complex generated by the displayed facets. -/
def complex : AbstractSimplicialComplex Vertex where
  faces := {s | s.Nonempty ∧ ∃ i, s ⊆ triangle i}
  isRelLowerSet_faces := fun _ ⟨hs, i, hi⟩ ↦
    ⟨hs, fun _ hsub hn ↦ ⟨hn, i, hsub.trans hi⟩⟩
  singleton_mem := fun v ↦ by
    obtain ⟨i, hi⟩ := every_vertex_occurs v
    exact ⟨Finset.singleton_nonempty v, i, Finset.singleton_subset_iff.mpr hi⟩

/-- Barycentric-coordinate realization of the quotient polyhedron. -/
def carrier : Set (stdSimplex ℝ Vertex) :=
  ⋃ i : Fin 45, ⋂ j : {j : Vertex // j ∉ triangle i},
    {x : stdSimplex ℝ Vertex | x.val j = 0}

theorem isClosed_carrier : IsClosed carrier := by
  apply isClosed_iUnion_of_finite
  intro i
  apply isClosed_iInter
  intro j
  exact isClosed_eq ((continuous_apply (j : Vertex)).comp continuous_subtype_val) continuous_const

abbrev Space := ↥carrier

instance : CompactSpace Space := isCompact_iff_compactSpace.mp isClosed_carrier.isCompact

def vertexPoint (v : Vertex) : Space := by
  refine ⟨stdSimplex.vertex v, ?_⟩
  obtain ⟨i, hi⟩ := every_vertex_occurs v
  refine Set.mem_iUnion.mpr ⟨i, Set.mem_iInter.mpr ?_⟩
  intro j
  exact Pi.single_eq_of_ne (fun h : j.val = v ↦ j.2 (h ▸ hi)) _

instance : Nontrivial Space := ⟨⟨vertexPoint 0, vertexPoint 1, fun h ↦
  (by decide : (0 : Vertex) ≠ 1) (stdSimplex.vertex_injective (congrArg Subtype.val h))⟩⟩

/-- The cyclically successive vertex pairs of an unclosed cyclic list. -/
def fan (v : Vertex) (c : List Vertex) : List (Finset Vertex) :=
  (c.zip (c.tail ++ c.take 1)).map fun (a, b) ↦ {v, a, b}

/-- Each edge of the cycle is an edge of the actual simplicial link of v. -/
def LinkCircle (v : Vertex) (c : List Vertex) : Prop :=
  c.Nodup ∧ 3 ≤ c.length ∧ ∀ F ∈ fan v c, F ∈ triangles

instance (v : Vertex) (c : List Vertex) : Decidable (LinkCircle v c) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ ∀ F ∈ fan v c, F ∈ triangles))

private def certificates (v : Vertex) : List (List Vertex × List (Fin 45)) :=
  match v.val with
  | 0 => [([3, 17, 1], [43, 44, 2]), ([5, 2, 8, 9, 1, 6], [8, 17, 16, 20, 11, 7]), ([11, 2, 12], [26, 29, 25]), ([14, 1, 6, 5, 2, 15], [35, 11, 7, 8, 38, 34])]
  | 1 => [([3, 0, 6, 7, 2, 4], [2, 11, 10, 14, 5, 1]), ([9, 0, 3, 4, 2, 10], [20, 2, 1, 5, 23, 19]), ([13, 2, 4, 3, 0, 14], [32, 5, 1, 2, 35, 31]), ([16, 2, 4, 3, 0, 17], [41, 5, 1, 2, 44, 40])]
  | 2 => [([4, 1, 7, 8, 0, 5], [5, 14, 13, 17, 8, 4]), ([10, 1, 4, 5, 0, 11], [23, 5, 4, 8, 26, 22]), ([12, 0, 5, 4, 1, 13], [29, 8, 4, 5, 32, 28]), ([15, 0, 5, 4, 1, 16], [38, 8, 4, 5, 41, 37])]
  | 3 => [([18, 17, 0, 1, 4], [42, 43, 2, 1, 0])]
  | 4 => [([18, 5, 2, 1, 3], [3, 4, 5, 1, 0])]
  | 5 => [([18, 6, 0, 2, 4], [6, 7, 8, 4, 3])]
  | 6 => [([18, 7, 1, 0, 5], [9, 10, 11, 7, 6])]
  | 7 => [([18, 8, 2, 1, 6], [12, 13, 14, 10, 9])]
  | 8 => [([18, 9, 0, 2, 7], [15, 16, 17, 13, 12])]
  | 9 => [([18, 10, 1, 0, 8], [18, 19, 20, 16, 15])]
  | 10 => [([18, 11, 2, 1, 9], [21, 22, 23, 19, 18])]
  | 11 => [([18, 12, 0, 2, 10], [24, 25, 26, 22, 21])]
  | 12 => [([18, 13, 2, 0, 11], [27, 28, 29, 25, 24])]
  | 13 => [([18, 14, 1, 2, 12], [30, 31, 32, 28, 27])]
  | 14 => [([18, 15, 0, 1, 13], [33, 34, 35, 31, 30])]
  | 15 => [([18, 16, 2, 0, 14], [36, 37, 38, 34, 33])]
  | 16 => [([18, 17, 1, 2, 15], [39, 40, 41, 37, 36])]
  | 17 => [([18, 3, 0, 1, 16], [42, 43, 44, 40, 39])]
  | _ => [([3, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4], [42, 39, 36, 33, 30, 27, 24, 21, 18, 15, 12, 9, 6, 3, 0])]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private theorem valid_certificates : ∀ v : Vertex, ∀ p ∈ certificates v,
    p.1.Nodup ∧ 3 ≤ p.1.length ∧ fan v p.1 = p.2.map triangle := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private theorem covered_corners : ∀ i : Fin 45, ∀ v ∈ triangle i,
    ∃ p ∈ certificates v, i ∈ p.2 := by decide

/-- Every triangular corner is contained in an embedded cycle of its vertex link.
The cyclic list has distinct vertices and all its consecutive pairs, including
its closing pair, span triangles with the given vertex. -/
theorem every_link_edge_on_circle (F : Finset Vertex) (hF : F ∈ triangles) (v : Vertex)
    (hv : v ∈ F) : ∃ c, LinkCircle v c ∧ F ∈ fan v c := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hF
  obtain ⟨p, hp, he⟩ := covered_corners i v hv
  obtain ⟨hn, hl, hfan⟩ := valid_certificates v p hp
  refine ⟨p.1, ⟨hn, hl, ?_⟩, hfan ▸ List.mem_map_of_mem he⟩
  intro T hT
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp (hfan ▸ hT)
  exact Finset.mem_image_of_mem _ (Finset.mem_univ j)

/-- Normalized lift of the +++-- attaching map, in turns rather than radians. -/
def turns (t : unitInterval) : ℝ := min (5 * (t : ℝ)) (6 - 5 * (t : ℝ))

theorem continuous_turns : Continuous turns := by unfold turns; fun_prop

@[simp] theorem turns_zero : turns 0 = 0 := by norm_num [turns]
@[simp] theorem turns_one : turns 1 = 1 := by norm_num [turns]

noncomputable def attachingLoop : Path (1 : Circle) 1 where
  toFun t := Circle.exp (2 * Real.pi * turns t)
  continuous_toFun := Circle.exp.continuous.comp (continuous_const.mul continuous_turns)
  source' := by simp
  target' := by simp

noncomputable def onceLoop : Path (1 : Circle) 1 where
  toFun t := Circle.exp (2 * Real.pi * (t : ℝ))
  continuous_toFun := Circle.exp.continuous.comp (continuous_const.mul continuous_subtype_val)
  source' := by simp
  target' := by simp

/-- The actual boundary word is based homotopic to a single positive circuit. -/
noncomputable def attachingHomotopy : attachingLoop.Homotopy onceLoop where
  toFun p := Circle.exp (2 * Real.pi * ((1 - (p.1 : ℝ)) * turns p.2 + (p.1 : ℝ) * (p.2 : ℝ)))
  continuous_toFun := by
    apply Circle.exp.continuous.comp
    exact continuous_const.mul
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_turns.comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)))
  map_zero_left := by intro t; simp [attachingLoop]
  map_one_left := by intro t; simp [onceLoop]
  prop' := by
    intro s t ht
    rcases ht with (rfl | rfl) <;> simp [attachingLoop]

end MO409299.FiveEdge

end


section

namespace MO409299.FiveEdge

open Set Topology

abbrev Ambient := Vertex → ℝ

def inclusion (x : Space) : Ambient := x.val.val

theorem continuous_inclusion : Continuous inclusion :=
  continuous_subtype_val.comp continuous_subtype_val

/-- Mass outside a specified triangle, ignoring negative coordinates. -/
noncomputable def excess (i : Fin 45) (x : Ambient) : ℝ :=
  ∑ j ∈ (triangle i)ᶜ, max 0 (x j)

noncomputable def threshold (x : Ambient) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ excess i x)

noncomputable def trimmed (x : Ambient) (j : Vertex) : ℝ := max 0 (x j - threshold x)

noncomputable def total (x : Ambient) : ℝ := ∑ j, trimmed x j

theorem continuous_excess (i : Fin 45) : Continuous (excess i) := by
  unfold excess
  fun_prop

theorem continuous_threshold : Continuous threshold :=
  Continuous.finset_inf'_apply _ (fun i _ ↦ continuous_excess i)

theorem continuous_trimmed (j : Vertex) : Continuous (fun x ↦ trimmed x j) :=
  continuous_const.max ((continuous_apply j).sub continuous_threshold)

theorem continuous_total : Continuous total :=
  continuous_finsetSum _ fun j _ ↦ continuous_trimmed j

theorem threshold_nonneg (x : Ambient) : 0 ≤ threshold x :=
  Finset.le_inf' _ _ fun _ _ ↦ Finset.sum_nonneg fun j _ ↦ le_max_left 0 (x j)

theorem threshold_inclusion (x : Space) : threshold (inclusion x) = 0 := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp x.property
  have hex : excess i (inclusion x) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hj' : j ∉ triangle i := Finset.mem_compl.mp hj
    have hz : inclusion x j = 0 := mem_iInter.mp hi ⟨j, hj'⟩
    simp [hz]
  exact le_antisymm ((Finset.inf'_le _ (Finset.mem_univ i)).trans (le_of_eq hex))
    (threshold_nonneg _)

theorem trimmed_inclusion (x : Space) (j : Vertex) : trimmed (inclusion x) j = inclusion x j := by
  rw [trimmed, threshold_inclusion, sub_zero, max_eq_right]
  exact x.val.property.1 j

theorem total_inclusion (x : Space) : total (inclusion x) = 1 := by
  unfold total
  simp_rw [trimmed_inclusion]
  exact x.val.property.2

/-- The set where thresholding leaves positive mass is an open neighborhood of the complex. -/
def retractDomain : Set Ambient := {x | 0 < total x}

theorem isOpen_retractDomain : IsOpen retractDomain := isOpen_lt continuous_const continuous_total

theorem inclusion_mem_domain (x : Space) : inclusion x ∈ retractDomain := by
  change 0 < total (inclusion x)
  rw [total_inclusion]
  norm_num

theorem support_trimmed (x : Ambient) : ∃ i : Fin 45, ∀ j ∉ triangle i, trimmed x j = 0 := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i ↦ excess i x)
  refine ⟨i, fun j hj ↦ ?_⟩
  have hle : x j ≤ excess i x :=
    (le_max_right 0 (x j)).trans (Finset.single_le_sum
      (fun k _ ↦ le_max_left 0 (x k)) (Finset.mem_compl.mpr hj))
  change max 0 (x j - threshold x) = 0
  have ht : threshold x = excess i x := hi
  exact max_eq_left (sub_nonpos.mpr (ht.symm ▸ hle))

/-- The neighborhood retraction trims coordinates below threshold and normalizes.
The least-excess triangle contains every surviving coordinate. -/
noncomputable def neighborhoodRetraction (x : retractDomain) : Space := by
  let point : stdSimplex ℝ Vertex := ⟨fun j ↦ trimmed x j / total x,
    (fun j ↦ div_nonneg (le_max_left _ _) (le_of_lt x.property)),
    by rw [← Finset.sum_div]; exact div_self (ne_of_gt x.property)⟩
  refine ⟨point, ?_⟩
  obtain ⟨i, hi⟩ := support_trimmed x
  refine mem_iUnion.mpr ⟨i, mem_iInter.mpr fun j ↦ ?_⟩
  change trimmed x j / total x = 0
  rw [hi j j.property, zero_div]

theorem continuous_neighborhoodRetraction : Continuous neighborhoodRetraction := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  apply continuous_pi
  intro j
  exact ((continuous_trimmed j).comp continuous_subtype_val).div
    (continuous_total.comp continuous_subtype_val) (fun x ↦ ne_of_gt x.property)

theorem neighborhoodRetraction_inclusion (x : Space) :
    neighborhoodRetraction ⟨inclusion x, inclusion_mem_domain x⟩ = x := by
  apply Subtype.ext
  apply Subtype.ext
  funext j
  change trimmed (inclusion x) j / total (inclusion x) = inclusion x j
  rw [trimmed_inclusion, total_inclusion, div_one]

/-- In every metric space in which the concrete model is closedly embedded, it is
a retract of an open neighborhood. -/
theorem metricANR (Y : Type*) [MetricSpace Y] (e : Space → Y) (he : IsClosedEmbedding e) :
    ∃ U : Set Y, IsOpen U ∧ ∃ hU : ∀ x, e x ∈ U,
      ∃ r : U → Space, Continuous r ∧ ∀ x, r ⟨e x, hU x⟩ = x := by
  obtain ⟨F, hF⟩ := ContinuousMap.exists_extension' he (⟨inclusion, continuous_inclusion⟩ : C(Space, Ambient))
  have heq (x : Space) : F (e x) = inclusion x := congrFun hF x
  let U := F ⁻¹' retractDomain
  have hU (x : Space) : e x ∈ U := by
    change F (e x) ∈ retractDomain
    rw [heq]
    exact inclusion_mem_domain x
  let G : U → retractDomain := fun y ↦ ⟨F y, y.property⟩
  refine ⟨U, isOpen_retractDomain.preimage F.continuous, hU, neighborhoodRetraction ∘ G,
    continuous_neighborhoodRetraction.comp ((F.continuous.comp continuous_subtype_val).subtype_mk _), ?_⟩
  intro x
  have hx : G ⟨e x, hU x⟩ = ⟨inclusion x, inclusion_mem_domain x⟩ := Subtype.ext (heq x)
  exact (congrArg neighborhoodRetraction hx).trans (neighborhoodRetraction_inclusion x)

end MO409299.FiveEdge

end


section

namespace MO409299.FiveEdge

/-- Points supported in a triangle incident to the vertex. -/
def closedStar (v : Vertex) : Set Space :=
  {x | ∃ i : Fin 45, v ∈ triangle i ∧ ∀ j : Vertex, j ∉ triangle i → inclusion x j = 0}

/-- Barycentric realization of the simplicial link. -/
abbrev Link (v : Vertex) := {x : Space // inclusion x v = 0 ∧ x ∈ closedStar v}

end MO409299.FiveEdge

end


section

namespace MO409299.FiveEdge

open Set

abbrev mass {v : Vertex} (x : Link v) (j : Vertex) : ℝ := inclusion x.val j

theorem continuous_mass {v : Vertex} (j : Vertex) :
    Continuous (fun x : Link v => mass x j) :=
  (continuous_apply j).comp (continuous_inclusion.comp continuous_subtype_val)

theorem mass_nonneg {v : Vertex} (x : Link v) (j : Vertex) : 0 ≤ mass x j :=
  x.val.val.property.1 j

theorem mass_sum {v : Vertex} (x : Link v) : ∑ j, mass x j = 1 := x.val.val.property.2

theorem link_ext {v : Vertex} {x y : Link v} (h : ∀ j, mass x j = mass y j) : x = y :=
  Subtype.ext (Subtype.ext (Subtype.ext (funext h)))

def TwoSupports {v : Vertex} (a b : Vertex) (x : Link v) : Prop :=
  ∀ j, j ≠ a → j ≠ b → mass x j = 0

theorem closed_twoSupports {v : Vertex} (a b : Vertex) :
    IsClosed {x : Link v | TwoSupports a b x} := by
  have h : {x : Link v | TwoSupports a b x} =
      ⋂ j : {j : Vertex // j ≠ a ∧ j ≠ b}, {x | mass x j = 0} := by
    ext x
    simp [TwoSupports]
  rw [h]
  exact isClosed_iInter fun j => isClosed_eq (continuous_mass j.val) continuous_const

theorem two_sum {a b : Vertex} (hab : a ≠ b) (f : Vertex → ℝ)
    (h : ∀ j, j ≠ a → j ≠ b → f j = 0) : ∑ j, f j = f a + f b := by
  calc
    ∑ j, f j = ∑ j ∈ ({a, b} : Finset Vertex), f j := by
      symm
      exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj =>
        h j (fun he => hj (by simp [he])) (fun he => hj (by simp [he]))
    _ = _ := by simp [hab]

theorem two_mass_sum {v a b : Vertex} (hab : a ≠ b) {x : Link v} (h : TwoSupports a b x) :
    mass x a + mass x b = 1 := (two_sum hab _ h).symm.trans (mass_sum x)

theorem two_ext {v a b : Vertex} (hab : a ≠ b) {x y : Link v}
    (hx : TwoSupports a b x) (hy : TwoSupports a b y) (hb : mass x b = mass y b) : x = y := by
  apply link_ext
  intro j
  by_cases ha : j = a
  · subst j
    linarith [two_mass_sum hab hx, two_mass_sum hab hy]
  by_cases hj : j = b
  · simpa [hj] using hb
  rw [hx j ha hj, hy j ha hj]

theorem two_supports_of_both_pos {v a b : Vertex} (hva : v ≠ a) (hvb : v ≠ b) (hab : a ≠ b)
    {x : Link v} (ha : 0 < mass x a) (hb : 0 < mass x b) : TwoSupports a b x := by
  obtain ⟨i, hvi, hi⟩ := x.property.2
  have hai : a ∈ triangle i := by by_contra hi'; exact ha.ne' (hi a hi')
  have hbi : b ∈ triangle i := by by_contra hi'; exact hb.ne' (hi b hi')
  have hset : ({v,a,b} : Finset Vertex) = triangle i := by
    apply Finset.eq_of_subset_of_card_le
    · intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl <;> assumption
    · simp [triangle_card, hva, hvb, hab]
  intro j hja hjb
  by_cases hjv : j = v
  · simpa [hjv] using x.property.1
  apply hi
  rw [← hset]
  simp [hjv,hja,hjb]

noncomputable def edgeCoord (a b : Vertex) (t : unitInterval) (j : Vertex) : ℝ :=
  (if j = a then 1 - (t : ℝ) else 0) + (if j = b then (t : ℝ) else 0)

theorem edgeCoord_simplex (a b : Vertex) (t : unitInterval) : edgeCoord a b t ∈ stdSimplex ℝ Vertex := by
  constructor
  · intro j
    exact add_nonneg (by split <;> simp_all [sub_nonneg.mpr t.property.2])
      (by split <;> simp_all [t.property.1])
  · simp [edgeCoord, Finset.sum_add_distrib]

noncomputable def edgeSection {v a b : Vertex} (hav : a ≠ v) (hbv : b ≠ v)
    (hF : {v,a,b} ∈ triangles) : C(unitInterval, Link v) := by
  let i := Classical.choose (Finset.mem_image.mp hF)
  have hi : triangle i = {v,a,b} := (Classical.choose_spec (Finset.mem_image.mp hF)).2
  have outside (t : unitInterval) (j : Vertex) (hj : j ∉ triangle i) :
      edgeCoord a b t j = 0 := by
    rw [hi] at hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    simp [edgeCoord, hj.2.1, hj.2.2]
  let point (t : unitInterval) : Space := ⟨⟨edgeCoord a b t, edgeCoord_simplex ..⟩,
    Set.mem_iUnion.mpr ⟨i, Set.mem_iInter.mpr fun j => outside t j j.property⟩⟩
  let f (t : unitInterval) : Link v := ⟨point t,
    by change edgeCoord a b t v = 0; simp [edgeCoord, Ne.symm hav, Ne.symm hbv],
    i, by rw [hi]; simp, outside t⟩
  refine ⟨f, ?_⟩
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  apply continuous_pi
  intro j
  change Continuous (fun t : unitInterval => edgeCoord a b t j)
  unfold edgeCoord
  split <;> split <;> fun_prop

@[simp] theorem mass_edgeSection {v a b : Vertex} (hav : a ≠ v) (hbv : b ≠ v)
    (hF : {v,a,b} ∈ triangles) (t : unitInterval) (j : Vertex) :
    mass (edgeSection hav hbv hF t) j = edgeCoord a b t j := by
  rfl

end MO409299.FiveEdge

end


section

namespace MO409299.FiveEdge

/-- A simple path in the link, closed by the selected edge of the facet. -/
structure LinkPathData (v : Vertex) (i : Fin 45) where
  N : ℕ
  two_le : 2 ≤ N
  node : Fin (N + 1) → Vertex
  inj : Function.Injective node
  avoid : ∀ j, node j ≠ v
  step : ∀ j : Fin N, {v, node j.castSucc, node j.succ} ∈ triangles
  closing : triangle i = {v, node 0, node (Fin.last N)}

private def pathList (i : Fin 45) (v : Vertex) : List Vertex :=
  match i.val with
  | 0 => match v.val with
    | 18 => [3, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4]
    | 3 => [18, 17, 0, 1, 4]
    | 4 => [18, 5, 2, 1, 3]
    | _ => []
  | 1 => match v.val with
    | 3 => [4, 18, 17, 0, 1]
    | 4 => [3, 18, 5, 2, 1]
    | 1 => [3, 0, 6, 7, 2, 4]
    | _ => []
  | 2 => match v.val with
    | 3 => [0, 17, 18, 4, 1]
    | 0 => [3, 17, 1]
    | 1 => [3, 4, 2, 7, 6, 0]
    | _ => []
  | 3 => match v.val with
    | 18 => [4, 3, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5]
    | 4 => [18, 3, 1, 2, 5]
    | 5 => [18, 6, 0, 2, 4]
    | _ => []
  | 4 => match v.val with
    | 4 => [5, 18, 3, 1, 2]
    | 5 => [4, 18, 6, 0, 2]
    | 2 => [4, 1, 7, 8, 0, 5]
    | _ => []
  | 5 => match v.val with
    | 4 => [1, 3, 18, 5, 2]
    | 1 => [4, 3, 0, 6, 7, 2]
    | 2 => [4, 5, 0, 8, 7, 1]
    | _ => []
  | 6 => match v.val with
    | 18 => [5, 4, 3, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6]
    | 5 => [18, 4, 2, 0, 6]
    | 6 => [18, 7, 1, 0, 5]
    | _ => []
  | 7 => match v.val with
    | 5 => [6, 18, 4, 2, 0]
    | 6 => [5, 18, 7, 1, 0]
    | 0 => [5, 2, 8, 9, 1, 6]
    | _ => []
  | 8 => match v.val with
    | 5 => [2, 4, 18, 6, 0]
    | 2 => [5, 4, 1, 7, 8, 0]
    | 0 => [5, 6, 1, 9, 8, 2]
    | _ => []
  | 9 => match v.val with
    | 18 => [6, 5, 4, 3, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7]
    | 6 => [18, 5, 0, 1, 7]
    | 7 => [18, 8, 2, 1, 6]
    | _ => []
  | 10 => match v.val with
    | 6 => [7, 18, 5, 0, 1]
    | 7 => [6, 18, 8, 2, 1]
    | 1 => [6, 0, 3, 4, 2, 7]
    | _ => []
  | 11 => match v.val with
    | 6 => [0, 5, 18, 7, 1]
    | 0 => [6, 5, 2, 8, 9, 1]
    | 1 => [6, 7, 2, 4, 3, 0]
    | _ => []
  | 12 => match v.val with
    | 18 => [7, 6, 5, 4, 3, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8]
    | 7 => [18, 6, 1, 2, 8]
    | 8 => [18, 9, 0, 2, 7]
    | _ => []
  | 13 => match v.val with
    | 7 => [8, 18, 6, 1, 2]
    | 8 => [7, 18, 9, 0, 2]
    | 2 => [7, 1, 4, 5, 0, 8]
    | _ => []
  | 14 => match v.val with
    | 7 => [1, 6, 18, 8, 2]
    | 1 => [7, 6, 0, 3, 4, 2]
    | 2 => [7, 8, 0, 5, 4, 1]
    | _ => []
  | 15 => match v.val with
    | 18 => [8, 7, 6, 5, 4, 3, 17, 16, 15, 14, 13, 12, 11, 10, 9]
    | 8 => [18, 7, 2, 0, 9]
    | 9 => [18, 10, 1, 0, 8]
    | _ => []
  | 16 => match v.val with
    | 8 => [9, 18, 7, 2, 0]
    | 9 => [8, 18, 10, 1, 0]
    | 0 => [8, 2, 5, 6, 1, 9]
    | _ => []
  | 17 => match v.val with
    | 8 => [2, 7, 18, 9, 0]
    | 2 => [8, 7, 1, 4, 5, 0]
    | 0 => [8, 9, 1, 6, 5, 2]
    | _ => []
  | 18 => match v.val with
    | 18 => [9, 8, 7, 6, 5, 4, 3, 17, 16, 15, 14, 13, 12, 11, 10]
    | 9 => [18, 8, 0, 1, 10]
    | 10 => [18, 11, 2, 1, 9]
    | _ => []
  | 19 => match v.val with
    | 9 => [10, 18, 8, 0, 1]
    | 10 => [9, 18, 11, 2, 1]
    | 1 => [9, 0, 3, 4, 2, 10]
    | _ => []
  | 20 => match v.val with
    | 9 => [0, 8, 18, 10, 1]
    | 0 => [9, 8, 2, 5, 6, 1]
    | 1 => [9, 10, 2, 4, 3, 0]
    | _ => []
  | 21 => match v.val with
    | 18 => [10, 9, 8, 7, 6, 5, 4, 3, 17, 16, 15, 14, 13, 12, 11]
    | 10 => [18, 9, 1, 2, 11]
    | 11 => [18, 12, 0, 2, 10]
    | _ => []
  | 22 => match v.val with
    | 10 => [11, 18, 9, 1, 2]
    | 11 => [10, 18, 12, 0, 2]
    | 2 => [10, 1, 4, 5, 0, 11]
    | _ => []
  | 23 => match v.val with
    | 10 => [1, 9, 18, 11, 2]
    | 1 => [10, 9, 0, 3, 4, 2]
    | 2 => [10, 11, 0, 5, 4, 1]
    | _ => []
  | 24 => match v.val with
    | 18 => [11, 10, 9, 8, 7, 6, 5, 4, 3, 17, 16, 15, 14, 13, 12]
    | 11 => [18, 10, 2, 0, 12]
    | 12 => [18, 13, 2, 0, 11]
    | _ => []
  | 25 => match v.val with
    | 11 => [12, 18, 10, 2, 0]
    | 12 => [11, 18, 13, 2, 0]
    | 0 => [11, 2, 12]
    | _ => []
  | 26 => match v.val with
    | 11 => [2, 10, 18, 12, 0]
    | 2 => [11, 10, 1, 4, 5, 0]
    | 0 => [11, 12, 2]
    | _ => []
  | 27 => match v.val with
    | 18 => [12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 17, 16, 15, 14, 13]
    | 12 => [18, 11, 0, 2, 13]
    | 13 => [18, 14, 1, 2, 12]
    | _ => []
  | 28 => match v.val with
    | 12 => [13, 18, 11, 0, 2]
    | 13 => [12, 18, 14, 1, 2]
    | 2 => [12, 0, 5, 4, 1, 13]
    | _ => []
  | 29 => match v.val with
    | 12 => [0, 11, 18, 13, 2]
    | 0 => [12, 11, 2]
    | 2 => [12, 13, 1, 4, 5, 0]
    | _ => []
  | 30 => match v.val with
    | 18 => [13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 17, 16, 15, 14]
    | 13 => [18, 12, 2, 1, 14]
    | 14 => [18, 15, 0, 1, 13]
    | _ => []
  | 31 => match v.val with
    | 13 => [14, 18, 12, 2, 1]
    | 14 => [13, 18, 15, 0, 1]
    | 1 => [13, 2, 4, 3, 0, 14]
    | _ => []
  | 32 => match v.val with
    | 13 => [2, 12, 18, 14, 1]
    | 2 => [13, 12, 0, 5, 4, 1]
    | 1 => [13, 14, 0, 3, 4, 2]
    | _ => []
  | 33 => match v.val with
    | 18 => [14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 17, 16, 15]
    | 14 => [18, 13, 1, 0, 15]
    | 15 => [18, 16, 2, 0, 14]
    | _ => []
  | 34 => match v.val with
    | 14 => [15, 18, 13, 1, 0]
    | 15 => [14, 18, 16, 2, 0]
    | 0 => [14, 1, 6, 5, 2, 15]
    | _ => []
  | 35 => match v.val with
    | 14 => [1, 13, 18, 15, 0]
    | 1 => [14, 13, 2, 4, 3, 0]
    | 0 => [14, 15, 2, 5, 6, 1]
    | _ => []
  | 36 => match v.val with
    | 18 => [15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 17, 16]
    | 15 => [18, 14, 0, 2, 16]
    | 16 => [18, 17, 1, 2, 15]
    | _ => []
  | 37 => match v.val with
    | 15 => [16, 18, 14, 0, 2]
    | 16 => [15, 18, 17, 1, 2]
    | 2 => [15, 0, 5, 4, 1, 16]
    | _ => []
  | 38 => match v.val with
    | 15 => [0, 14, 18, 16, 2]
    | 0 => [15, 14, 1, 6, 5, 2]
    | 2 => [15, 16, 1, 4, 5, 0]
    | _ => []
  | 39 => match v.val with
    | 18 => [16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 17]
    | 16 => [18, 15, 2, 1, 17]
    | 17 => [18, 3, 0, 1, 16]
    | _ => []
  | 40 => match v.val with
    | 16 => [17, 18, 15, 2, 1]
    | 17 => [16, 18, 3, 0, 1]
    | 1 => [16, 2, 4, 3, 0, 17]
    | _ => []
  | 41 => match v.val with
    | 16 => [2, 15, 18, 17, 1]
    | 2 => [16, 15, 0, 5, 4, 1]
    | 1 => [16, 17, 0, 3, 4, 2]
    | _ => []
  | 42 => match v.val with
    | 18 => [17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3]
    | 17 => [18, 16, 1, 0, 3]
    | 3 => [18, 4, 1, 0, 17]
    | _ => []
  | 43 => match v.val with
    | 17 => [3, 18, 16, 1, 0]
    | 3 => [17, 18, 4, 1, 0]
    | 0 => [17, 1, 3]
    | _ => []
  | 44 => match v.val with
    | 17 => [1, 16, 18, 3, 0]
    | 1 => [17, 16, 2, 4, 3, 0]
    | 0 => [17, 3, 1]
    | _ => []
  | _ => []

private def countSteps (l : List Vertex) := l.length - 1

private def readNode (l : List Vertex) (j : Fin (countSteps l + 1)) : Vertex :=
  l.getD j.val 0

private def Good (i : Fin 45) (v : Vertex) (l : List Vertex) : Prop :=
  2 ≤ countSteps l ∧
  (∀ j k, readNode l j = readNode l k → j = k) ∧
  (∀ j, readNode l j ≠ v) ∧
  (∀ j : Fin (countSteps l), {v, readNode l j.castSucc, readNode l j.succ} ∈ triangles) ∧
  triangle i = {v, readNode l 0, readNode l (Fin.last (countSteps l))}

private instance (i : Fin 45) (v : Vertex) (l : List Vertex) : Decidable (Good i v l) := by
  unfold Good
  infer_instance

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem all_good : ∀ i v, v ∈ triangle i → Good i v (pathList i v) := by decide

theorem exists_linkPathData (i : Fin 45) (v : Vertex) (hv : v ∈ triangle i) :
    Nonempty (LinkPathData v i) := by
  obtain ⟨hN, hj, ha, hs, hc⟩ := all_good i v hv
  exact ⟨⟨_, hN, _, fun _ _ => hj _ _, ha, hs, hc⟩⟩

end MO409299.FiveEdge

end


section

namespace MO409299.FiveEdge.LinkPathData

open Set
variable {v : Vertex} {i : Fin 45} (P : LinkPathData v i)

def first := P.node 0
def last := P.node (Fin.last P.N)

theorem first_ne_last : P.first ≠ P.last := by
  intro h
  have hh := congrArg Fin.val (P.inj h)
  have := P.two_le
  simp at hh
  omega

noncomputable def level (j : Fin (P.N + 1)) : unitInterval :=
  ⟨(j.val : ℝ) / (P.N : ℝ), by
    have hN : 0 < (P.N : ℝ) := by exact_mod_cast (show 0 < P.N by have := P.two_le; omega)
    exact ⟨by positivity, (div_le_one hN).mpr (by exact_mod_cast (show j.val ≤ P.N by omega))⟩⟩

noncomputable def label (a : Vertex) : unitInterval := by
  classical
  exact if h : ∃ j, P.node j = a then P.level h.choose else 0

@[simp] theorem label_node (j : Fin (P.N + 1)) : P.label (P.node j) = P.level j := by
  rw [label, dif_pos (show ∃ k, P.node k = P.node j from ⟨j,rfl⟩)]
  congr 1
  exact P.inj (Classical.choose_spec (show ∃ k, P.node k = P.node j from ⟨j,rfl⟩))

@[simp] theorem label_first : P.label P.first = 0 := by
  rw [first, label_node]
  apply Subtype.ext
  simp [level]

@[simp] theorem label_last : P.label P.last = 1 := by
  rw [last, label_node]
  apply Subtype.ext
  change (P.N : ℝ) / P.N = 1
  exact div_self (by exact_mod_cast (show P.N ≠ 0 by have := P.two_le; omega))

noncomputable def height : C(Link v, unitInterval) := by
  let m (x : Link v) := ∑ j, mass x j * (P.label j : ℝ)
  have hbounds (x : Link v) : m x ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact Finset.sum_nonneg fun j _ => mul_nonneg (mass_nonneg x j) (P.label j).property.1
    · calc
        _ ≤ ∑ j, mass x j := Finset.sum_le_sum fun j _ =>
          mul_le_of_le_one_right (mass_nonneg x j) (P.label j).property.2
        _ = 1 := mass_sum x
  exact ⟨fun x => ⟨m x, hbounds x⟩,
    (continuous_finsetSum _ fun j _ => (continuous_mass j).mul continuous_const).subtype_mk _⟩

theorem height_eq_last {x : Link v} (hx : TwoSupports P.first P.last x) :
    (P.height x : ℝ) = mass x P.last := by
  change (∑ j, mass x j * (P.label j : ℝ)) = _
  rw [two_sum P.first_ne_last _ (fun j hj hk => by rw [hx j hj hk, zero_mul])]
  simp

theorem height_edge {a b : Vertex} (ha : a ≠ v) (hb : b ≠ v) (hF : {v,a,b} ∈ triangles)
    (t : unitInterval) :
    (P.height (edgeSection ha hb hF t) : ℝ) =
      (1 - (t : ℝ)) * (P.label a : ℝ) + (t : ℝ) * (P.label b : ℝ) := by
  change (∑ j, mass (edgeSection ha hb hF t) j * (P.label j : ℝ)) = _
  simp [edgeCoord, add_mul, ite_mul, Finset.sum_add_distrib]

noncomputable def side (j : Fin P.N) : C(unitInterval, Link v) :=
  edgeSection (P.avoid j.castSucc) (P.avoid j.succ) (P.step j)

noncomputable def base : C(unitInterval, Link v) :=
  edgeSection (P.avoid 0) (P.avoid (Fin.last P.N)) (by
    rw [← P.closing]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i))

theorem height_side (j : Fin P.N) (t : unitInterval) :
    (P.height (P.side j t) : ℝ) = ((j.val : ℝ) + (t : ℝ)) / P.N := by
  rw [side, height_edge, label_node, label_node]
  change (1 - (t : ℝ)) * ((j.val : ℝ) / P.N) + (t : ℝ) * (((j.val + 1 : ℕ) : ℝ) / P.N) = _
  push_cast
  ring

theorem height_base (t : unitInterval) : P.height (P.base t) = t := by
  apply Subtype.ext
  rw [base, height_edge]
  change (1 - (t : ℝ)) * (P.label P.first : ℝ) + (t : ℝ) * (P.label P.last : ℝ) = _
  simp

def otherEdges : Set (Link v) := {x | mass x P.first = 0 ∨ mass x P.last = 0}
def chosenEdge : Set (Link v) := {x | TwoSupports P.first P.last x}

theorem closed_other : IsClosed P.otherEdges :=
  (isClosed_eq (continuous_mass P.first) continuous_const).union
    (isClosed_eq (continuous_mass P.last) continuous_const)

theorem closed_chosen : IsClosed P.chosenEdge := closed_twoSupports _ _

theorem covers : P.otherEdges ∪ P.chosenEdge = univ := by
  apply Set.eq_univ_of_forall
  intro x
  by_cases hz : mass x P.first = 0 ∨ mass x P.last = 0
  · exact Or.inl hz
  · push Not at hz
    exact Or.inr (two_supports_of_both_pos (P.avoid 0).symm (P.avoid _).symm P.first_ne_last
      (lt_of_le_of_ne (mass_nonneg x _) hz.1.symm) (lt_of_le_of_ne (mass_nonneg x _) hz.2.symm))

theorem seam (x : Link v) (hA : x ∈ P.otherEdges) (hD : x ∈ P.chosenEdge) :
    P.height x = 0 ∨ P.height x = 1 := by
  have hh := two_mass_sum P.first_ne_last hD
  rcases hA with h | h
  · right
    apply Subtype.ext
    rw [P.height_eq_last hD]
    simpa [h] using hh
  · exact Or.inl (Subtype.ext ((P.height_eq_last hD).trans h))

theorem height_injOn : P.chosenEdge.InjOn P.height := by
  intro x hx y hy hxy
  exact two_ext P.first_ne_last hx hy ((P.height_eq_last hx).symm.trans
    ((congrArg Subtype.val hxy).trans (P.height_eq_last hy)))

theorem base_mem (t : unitInterval) : P.base t ∈ P.chosenEdge := by
  intro j hj hk
  change j ≠ P.node 0 at hj
  change j ≠ P.node (Fin.last P.N) at hk
  simp [base, edgeCoord, hj, hk]

theorem side_mem (j : Fin P.N) (t : unitInterval) : P.side j t ∈ P.otherEdges := by
  have hN := P.two_le
  by_cases h : j.val = 0
  · right
    have h₁ : P.last ≠ P.node j.castSucc := by
      intro e; have he := congrArg Fin.val (P.inj e); simp at he; omega
    have h₂ : P.last ≠ P.node j.succ := by
      intro e; have he := congrArg Fin.val (P.inj e); simp at he; omega
    simp [side, edgeCoord, h₁, h₂]
  · left
    have h₁ : P.first ≠ P.node j.castSucc := by
      intro e; have he := congrArg Fin.val (P.inj e); simp at he; omega
    have h₂ : P.first ≠ P.node j.succ := by
      intro e; have he := congrArg Fin.val (P.inj e); simp at he
    simp [side, edgeCoord, h₁, h₂]

end MO409299.FiveEdge.LinkPathData

end


section

namespace MO409299.Arc

noncomputable section

private def point (t : unitInterval) : ℂ :=
  ((2*(t:ℝ)-1 : ℝ) : ℂ) + (Real.sqrt (4*(t:ℝ)*(1-t)):ℂ) * Complex.I

private theorem point_re (t : unitInterval) : (point t).re = 2*(t:ℝ)-1 := by simp [point]

private theorem point_im (t : unitInterval) :
    (point t).im = Real.sqrt (4*(t:ℝ)*(1-t)) := by simp [point]

private theorem point_norm (t : unitInterval) : ‖point t‖ = 1 := by
  have ht := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) t.2.1) (sub_nonneg.mpr t.2.2)
  have hs := Real.sq_sqrt ht
  have hn := Complex.normSq_eq_norm_sq (point t)
  rw [Complex.normSq_apply, point_re, point_im] at hn
  nlinarith [norm_nonneg (point t)]

/-- Upper semicircle, from minus one to one. -/
def up : C(unitInterval, Circle) where
  toFun t := ⟨point t, mem_sphere_zero_iff_norm.mpr (point_norm t)⟩
  continuous_toFun := Continuous.subtype_mk (by unfold point; fun_prop)
    (fun t => mem_sphere_zero_iff_norm.mpr (point_norm t))

/-- Lower semicircle, with the same initial and final vertices as the upper one. -/
def down : C(unitInterval, Circle) where
  toFun t := (up t)⁻¹
  continuous_toFun := up.continuous.inv

@[simp] theorem up_re (t : unitInterval) : (up t : ℂ).re = 2*(t:ℝ)-1 := point_re t
@[simp] theorem up_im (t : unitInterval) :
    (up t : ℂ).im = Real.sqrt (4*(t:ℝ)*(1-t)) := point_im t
@[simp] theorem down_re (t : unitInterval) : (down t : ℂ).re = 2*(t:ℝ)-1 := by
  change (((up t)⁻¹ : Circle) : ℂ).re = _
  simp
@[simp] theorem down_im (t : unitInterval) :
    (down t : ℂ).im = -Real.sqrt (4*(t:ℝ)*(1-t)) := by
  change (((up t)⁻¹ : Circle) : ℂ).im = _
  simp

private theorem read_mem (z : Circle) : ((z:ℂ).re+1)/2 ∈ unitInterval := by
  have h := Complex.abs_re_le_norm (z:ℂ)
  rw [Circle.norm_coe, abs_le] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Both arcs use the same coordinate, increasing with the real part. -/
def read : C(Circle, unitInterval) where
  toFun z := ⟨((z:ℂ).re+1)/2, read_mem z⟩
  continuous_toFun := Continuous.subtype_mk (by
    have hc : Continuous (fun z : Circle => (z : ℂ)) := continuous_subtype_val
    fun_prop) read_mem

@[simp] theorem read_val (z : Circle) : (read z:ℝ) = ((z:ℂ).re+1)/2 := rfl
@[simp] theorem read_up (t : unitInterval) : read (up t) = t := by
  apply Subtype.ext
  rw [read_val, up_re]
  ring
@[simp] theorem read_down (t : unitInterval) : read (down t) = t := by
  apply Subtype.ext
  rw [read_val, down_re]
  ring

private theorem height_sq (z : Circle) :
    4*(read z:ℝ)*(1-(read z:ℝ)) = (z:ℂ).im^2 := by
  have h := Circle.normSq_coe z
  rw [Complex.normSq_apply] at h
  rw [read_val]
  nlinarith

theorem up_read (z : Circle) (hz : 0 ≤ (z:ℂ).im) : up (read z) = z := by
  apply Circle.ext
  apply Complex.ext
  · rw [up_re, read_val]; ring
  · rw [up_im, height_sq, Real.sqrt_sq hz]

theorem down_read (z : Circle) (hz : (z:ℂ).im ≤ 0) : down (read z) = z := by
  apply Circle.ext
  apply Complex.ext
  · rw [down_re, read_val]; ring
  · rw [down_im, height_sq, Real.sqrt_sq_eq_abs, abs_of_nonpos hz, neg_neg]

@[simp] theorem up_zero : up 0 = -1 := by
  apply Circle.ext
  apply Complex.ext <;> norm_num
@[simp] theorem up_one : up 1 = 1 := by
  apply Circle.ext
  apply Complex.ext <;> norm_num
@[simp] theorem down_zero : down 0 = -1 := by
  apply Circle.ext
  apply Complex.ext <;> norm_num
@[simp] theorem down_one : down 1 = 1 := by
  apply Circle.ext
  apply Complex.ext <;> norm_num

theorem up_im_nonneg (t : unitInterval) : 0 ≤ (up t : ℂ).im := by
  rw [up_im]
  exact Real.sqrt_nonneg _

theorem down_im_nonpos (t : unitInterval) : (down t : ℂ).im ≤ 0 := by
  rw [down_im]
  exact neg_nonpos.mpr (Real.sqrt_nonneg _)

theorem down_im_neg (t : unitInterval) (h0 : 0 < t) (h1 : t < 1) :
    (down t : ℂ).im < 0 := by
  rw [down_im, neg_lt_zero, Real.sqrt_pos]
  exact mul_pos (mul_pos (by norm_num) (show 0 < (t:ℝ) from h0))
    (sub_pos.mpr (show (t:ℝ) < 1 from h1))

private theorem read_endpoint (z : Circle) (h : (z:ℂ).im = 0) :
    read z = 0 ∨ read z = 1 := by
  have ha := height_sq z
  rw [h] at ha
  rcases eq_or_lt_of_le (read z).2.1 with he | hp
  · left
    exact Subtype.ext he.symm
  · right
    apply Subtype.ext
    by_contra hne
    have hlt : (read z:ℝ) < 1 := lt_of_le_of_ne (read z).2.2 hne
    have hpos := mul_pos (mul_pos (by norm_num : (0:ℝ)<4) hp) (sub_pos.mpr hlt)
    nlinarith

variable {Y : Type*} [TopologicalSpace Y]

/-- Glue two paths at both endpoints by assigning one path to each semicircle. -/
def gluePaths (p q : C(unitInterval,Y)) (h0 : p 0 = q 0) (h1 : p 1 = q 1) : C(Circle,Y) where
  toFun z := if 0 ≤ (z:ℂ).im then p (read z) else q (read z)
  continuous_toFun := by
    apply (p.continuous.comp read.continuous).if_le (q.continuous.comp read.continuous)
      continuous_const (Complex.continuous_im.comp continuous_subtype_val)
    intro z hz
    change p (read z) = q (read z)
    rcases read_endpoint z hz.symm with h | h
    · simpa [h] using h0
    · simpa [h] using h1

theorem gluePaths_up (p q : C(unitInterval,Y)) (h0 : p 0 = q 0) (h1 : p 1 = q 1)
    (t : unitInterval) : gluePaths p q h0 h1 (up t) = p t := by
  change (if 0 ≤ (up t:ℂ).im then _ else _) = _
  rw [if_pos (up_im_nonneg t), read_up]

theorem gluePaths_down (p q : C(unitInterval,Y)) (h0 : p 0 = q 0) (h1 : p 1 = q 1)
    (t : unitInterval) : gluePaths p q h0 h1 (down t) = q t := by
  change (if 0 ≤ (down t:ℂ).im then _ else _) = _
  by_cases hn : 0 ≤ (down t:ℂ).im
  · rw [if_pos hn, read_down]
    have he := le_antisymm (down_im_nonpos t) hn
    rcases read_endpoint (down t) he with h | h
    · rw [read_down] at h; simpa [h] using h0
    · rw [read_down] at h; simpa [h] using h1
  · rw [if_neg hn, read_down]

end
end MO409299.Arc

end


section

namespace MO409299.Arc

open Set

variable {Y : Type*} [TopologicalSpace Y]

/-- A circle-valued map with a continuous section, together with its
two height branches and the fibers over the interior of the lower branch. -/
structure Assembly (A D : Set Y) (height : C(Y,unitInterval)) where
  h : C(Y,Circle)
  c : C(Circle,Y)
  rightInverse : Function.RightInverse c h
  onA : ∀ x ∈ A, h x = up (height x)
  onD : ∀ x ∈ D, h x = down (height x)
  fiber : ∀ x ∈ D, 0 < height x → height x < 1 → ∀ y, h y = h x →
    y ∈ D ∧ height y = height x

theorem Assembly.uniqueFiber {A D : Set Y} {height : C(Y,unitInterval)}
    (a : Assembly A D height) (hinj : D.InjOn height)
    (x : Y) (hx : x ∈ D) (h0 : 0 < height x) (h1 : height x < 1)
    (y : Y) (heq : a.h y = a.h x) : y = x := by
  obtain ⟨hy, hheight⟩ := a.fiber x hx h0 h1 y heq
  exact hinj hy hx hheight

/-- Glue upper and lower circle arcs over a closed cover. The two interval
sections of the height function glue in the opposite direction. -/
noncomputable def assemble (A D : Set Y) (hA : IsClosed A) (hD : IsClosed D)
    (cover : A ∪ D = Set.univ) (height : C(Y,unitInterval))
    (seam : ∀ x ∈ A, x ∈ D → height x = 0 ∨ height x = 1)
    (p q : C(unitInterval,Y)) (hp : ∀ t, p t ∈ A) (hq : ∀ t, q t ∈ D)
    (h0 : p 0 = q 0) (h1 : p 1 = q 1)
    (hph : ∀ t, height (p t) = t) (hqh : ∀ t, height (q t) = t) : Assembly A D height := by
  classical
  let f := fun y : Y => if y ∈ D then down (height y) else up (height y)
  have lower (x : Y) (hx : x ∈ D) : f x = down (height x) := if_pos hx
  have upper (x : Y) (hx : x ∈ A) : f x = up (height x) := by
    by_cases hxD : x ∈ D
    · rw [lower x hxD]
      rcases seam x hx hxD with h | h <;> simp [h]
    · exact if_neg hxD
  have hc : Continuous f := by
    have onA : ContinuousOn f A :=
      (up.continuous.comp height.continuous).continuousOn.congr (fun x hx => upper x hx)
    have onD : ContinuousOn f D :=
      (down.continuous.comp height.continuous).continuousOn.congr (fun x hx => lower x hx)
    exact continuousOn_univ.mp (cover ▸ onA.union_of_isClosed onD hA hD)
  let h : C(Y,Circle) := ⟨f,hc⟩
  let c := gluePaths p q h0 h1
  have hread (y : Y) : read (h y) = height y := by
    change read (f y) = height y
    by_cases hy : y ∈ D <;> simp [f,hy]
  refine ⟨h, c, ?_, upper, lower, ?_⟩
  · intro z
    by_cases hz : 0 ≤ (z:ℂ).im
    · calc
        h (c z) = h (p (read z)) := congrArg h <|
          (congrArg c (up_read z hz).symm).trans (gluePaths_up p q h0 h1 (read z))
        _ = up (height (p (read z))) := upper _ (hp _)
        _ = z := by rw [hph, up_read z hz]
    · have hz' := le_of_lt (lt_of_not_ge hz)
      calc
        h (c z) = h (q (read z)) := congrArg h <|
          (congrArg c (down_read z hz').symm).trans (gluePaths_down p q h0 h1 (read z))
        _ = down (height (q (read z))) := lower _ (hq _)
        _ = z := by rw [hqh, down_read z hz']
  · intro x hx h0x h1x y heq
    refine ⟨?_, (hread y).symm.trans ((congrArg read heq).trans (hread x))⟩
    by_contra hy
    have hyA : y ∈ A := by
      have hc' : y ∈ A ∪ D := cover ▸ Set.mem_univ y
      exact hc'.resolve_right hy
    have hypos : 0 ≤ (h y:ℂ).im := by
      change 0 ≤ (f y:ℂ).im
      rw [upper y hyA]
      exact up_im_nonneg _
    have hxneg : (h x:ℂ).im < 0 := by
      change (f x:ℂ).im < 0
      rw [lower x hx]
      exact down_im_neg _ h0x h1x
    rw [heq] at hypos
    exact (not_lt_of_ge hypos) hxneg

end MO409299.Arc

end


section

namespace MO409299.FiveEdge.LinkPathData

variable {v : Vertex} {i : Fin 45} (P : LinkPathData v i)

theorem side_join (j k : Fin P.N) (h : j.val + 1 = k.val) : P.side j 1 = P.side k 0 := by
  have hnode : j.succ = k.castSucc := Fin.ext h
  apply link_ext
  intro a
  simp [side, edgeCoord, hnode]

theorem side_start (hn : 0 < P.N) : P.side ⟨0,hn⟩ 0 = P.base 0 := by
  apply link_ext
  intro a
  simp [side, base, edgeCoord]

theorem side_end (hn : 0 < P.N) : P.side ⟨P.N-1, by omega⟩ 1 = P.base 1 := by
  have hnode : (⟨P.N-1, by omega⟩ : Fin P.N).succ = Fin.last P.N := by
    apply Fin.ext
    change P.N - 1 + 1 = P.N
    omega
  apply link_ext
  intro a
  simp [side, base, edgeCoord, hnode]

theorem corner_circle_of_path (p : C(unitInterval, Link v))
    (hs : ∀ t, P.height (p t) = t) (hmem : ∀ t, ∃ j u, p t = P.side j u)
    (h₀ : p 0 = P.base 0) (h₁ : p 1 = P.base 1) :
    ∃ h : C(Link v, Circle), ∃ c : C(Circle, Link v), (∀ z, h (c z) = z) ∧
      ∀ u : Link v, (∀ j ∈ (triangle i).erase v, 0 < inclusion u.val j) →
        ∀ w : Link v, h w = h u → w = u := by
  have hp (t) : p t ∈ P.otherEdges := by
    obtain ⟨j, s, he⟩ := hmem t
    exact he ▸ P.side_mem j s
  let asm := MO409299.Arc.assemble P.otherEdges P.chosenEdge P.closed_other P.closed_chosen
    P.covers P.height P.seam p P.base hp P.base_mem h₀ h₁ hs P.height_base
  refine ⟨asm.h, asm.c, asm.rightInverse, ?_⟩
  intro u hu w hwu
  have ha : 0 < mass u P.first := hu P.first (Finset.mem_erase.mpr ⟨P.avoid 0, by rw [P.closing]; simp [first]⟩)
  have hb : 0 < mass u P.last :=
    hu P.last (Finset.mem_erase.mpr ⟨P.avoid _, by rw [P.closing]; simp [last]⟩)
  have hD : u ∈ P.chosenEdge :=
    two_supports_of_both_pos (P.avoid 0).symm (P.avoid _).symm P.first_ne_last ha hb
  apply asm.uniqueFiber P.height_injOn u hD _ _ w hwu
  · change (0 : ℝ) < (P.height u : ℝ)
    rwa [P.height_eq_last hD]
  · change (P.height u : ℝ) < 1
    rw [P.height_eq_last hD]
    linarith [two_mass_sum P.first_ne_last hD]

end MO409299.FiveEdge.LinkPathData

end


section

namespace MO409299.IntervalSections

/-- A continuous height that maps a compact subset bijectively to the unit interval
has a continuous section taking values in that subset. -/
theorem exists_section_of_isCompact {Y : Type*} [TopologicalSpace Y]
    (H : C(Y, ℝ)) {G : Set Y} (hG : IsCompact G)
    (hH : Set.BijOn H G (Set.Icc (0 : ℝ) 1)) :
    ∃ p : C(unitInterval, Y), ∀ t : unitInterval, p t ∈ G ∧ H (p t) = (t : ℝ) := by
  let _ : CompactSpace G := isCompact_iff_compactSpace.mp hG
  let height : G → unitInterval := fun y => ⟨H y, hH.mapsTo y.property⟩
  have hHeight : Function.Bijective height := by
    constructor
    · intro a b hab
      exact Subtype.ext (hH.injOn a.property b.property (congrArg Subtype.val hab))
    · intro t
      obtain ⟨y, hy, heq⟩ := hH.surjOn t.property
      exact ⟨⟨y, hy⟩, Subtype.ext heq⟩
  have hContinuous : Continuous height :=
    (H.continuous.comp continuous_subtype_val).subtype_mk _
  let e : G ≃ₜ unitInterval :=
    Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective height hHeight) hContinuous
  refine ⟨⟨fun t => (e.symm t : Y), continuous_subtype_val.comp e.symm.continuous⟩, ?_⟩
  intro t
  exact ⟨(e.symm t).property, congrArg Subtype.val (e.apply_symm_apply t)⟩

end MO409299.IntervalSections

end


section

namespace MO409299.IntervalSections

open Set

variable {Y : Type*} [TopologicalSpace Y]

/-- Segments with consecutive equal height intervals and matching endpoints
form a continuous section of height. The section uses only the given segments. -/
theorem path_of_segments {N : ℕ} (hN : 0 < N) (H : C(Y,unitInterval))
    (seg : Fin N → C(unitInterval,Y))
    (hh : ∀ j t, (H (seg j t) : ℝ) = ((j.val:ℝ)+(t:ℝ))/N)
    (join : ∀ j k : Fin N, j.val+1 = k.val → seg j 1 = seg k 0) :
    ∃ p : C(unitInterval,Y), (∀ t, H (p t) = t) ∧
      (∀ t, ∃ j s, p t = seg j s) ∧ p 0 = seg ⟨0,hN⟩ 0 ∧
      p 1 = seg ⟨N-1, by omega⟩ 1 := by
  let first : Fin N := ⟨0,hN⟩
  let last : Fin N := ⟨N-1, by omega⟩
  let G := ⋃ j : Fin N, Set.range (seg j)
  let height : C(Y,ℝ) := ⟨fun y => (H y : ℝ), continuous_subtype_val.comp H.continuous⟩
  have hpos : (0:ℝ) < N := by exact_mod_cast hN
  have hfirst : height (seg first 0) = 0 := by
    change (H (seg first 0) : ℝ) = 0
    rw [hh]; simp [first]
  have hlast : height (seg last 1) = 1 := by
    change (H (seg last 1) : ℝ) = 1
    rw [hh]
    simp [last, Nat.cast_sub (by omega : 1 ≤ N), hpos.ne']
  have memG (j : Fin N) (t : unitInterval) : seg j t ∈ G :=
    Set.mem_iUnion.mpr ⟨j, ⟨t, rfl⟩⟩
  have adj (j k : Fin N) (hjk : j.val < k.val) (t s : unitInterval)
      (heq : (j.val:ℝ)+t = (k.val:ℝ)+s) : seg j t = seg k s := by
    have hstep : (j.val:ℝ)+1 ≤ k.val := by exact_mod_cast (show j.val+1 ≤ k.val by omega)
    have hback : (k.val:ℝ) ≤ j.val+1 := by linarith [t.2.2, s.2.1]
    have he : j.val+1 = k.val := by exact_mod_cast le_antisymm hstep hback
    have ht : t = 1 := Subtype.ext (by change (t:ℝ) = 1; linarith [s.2.1,t.2.2])
    have hs : s = 0 := Subtype.ext (by change (s:ℝ) = 0; linarith [s.2.1,t.2.2])
    simpa [ht, hs] using join j k he
  have hinj : G.InjOn height := by
    intro x hx y hy hxy
    obtain ⟨j, t, rfl⟩ := Set.mem_iUnion.mp hx
    obtain ⟨k, s, rfl⟩ := Set.mem_iUnion.mp hy
    change (H (seg j t) : ℝ) = (H (seg k s) : ℝ) at hxy
    rw [hh,hh,div_left_inj' hpos.ne'] at hxy
    rcases lt_trichotomy j.val k.val with hlt | he | hgt
    · exact adj j k hlt t s hxy
    · have he' : j = k := Fin.ext he
      subst k
      exact congrArg (seg j) (Subtype.ext (add_left_cancel hxy))
    · exact (adj k j hgt s t hxy.symm).symm
  have hsurj : Set.SurjOn height G (Icc (0:ℝ) 1) := by
    intro t ht
    rcases lt_or_eq_of_le ht.2 with hlt | rfl
    · have hm : 0 ≤ t*N := mul_nonneg ht.1 hpos.le
      let i := ⌊t*N⌋₊
      have hi : i < N := (Nat.floor_lt hm).mpr (by nlinarith [mul_lt_mul_of_pos_right hlt hpos])
      let j : Fin N := ⟨i,hi⟩
      let s : unitInterval := ⟨t*N-i, by
        have hle : (i:ℝ) ≤ t*N := Nat.floor_le hm
        have hlt' : t*N < (i:ℝ)+1 := Nat.lt_floor_add_one _
        exact ⟨by linarith, by linarith⟩⟩
      refine ⟨seg j s, memG j s, ?_⟩
      change (H (seg j s) : ℝ) = t
      rw [hh, div_eq_iff hpos.ne']
      dsimp [s,j]
      ring
    · exact ⟨seg last 1, memG last 1, hlast⟩
  have hG : IsCompact G := isCompact_iUnion (fun j => isCompact_range (seg j).continuous)
  obtain ⟨p, hp⟩ := exists_section_of_isCompact height hG
    ⟨(fun y _ => (H y).2), hinj, hsurj⟩
  refine ⟨p, fun t => Subtype.ext (hp t).2, ?_, ?_, ?_⟩
  · intro t
    obtain ⟨j, s, hs⟩ := Set.mem_iUnion.mp (hp t).1
    exact ⟨j,s,hs.symm⟩
  · exact hinj (hp 0).1 (memG first 0) ((hp 0).2.trans hfirst.symm)
  · exact hinj (hp 1).1 (memG last 1) ((hp 1).2.trans hlast.symm)

end MO409299.IntervalSections

end


section

namespace MO409299.FiveEdge

/-- Every corner of every facet of the concrete five-edge polyhedron admits a continuous
circle quotient of the vertex link with a continuous section. Each point in the
relative interior of the distinguished link edge is the sole point in its fiber. -/
theorem link_circle_at_corner (i : Fin 45) (v : Vertex) (hv : v ∈ triangle i) :
    ∃ h : C(Link v, Circle), ∃ c : C(Circle, Link v), (∀ z, h (c z) = z) ∧
      ∀ u : Link v, (∀ j ∈ (triangle i).erase v, 0 < inclusion u.val j) →
        ∀ w : Link v, h w = h u → w = u := by
  obtain ⟨P⟩ := exists_linkPathData i v hv
  have hn : 0 < P.N := by have := P.two_le; omega
  obtain ⟨p, hs, hm, h₀, h₁⟩ := MO409299.IntervalSections.path_of_segments
    hn P.height P.side P.height_side P.side_join
  exact P.corner_circle_of_path p hs hm (h₀.trans (P.side_start hn)) (h₁.trans (P.side_end hn))

end MO409299.FiveEdge

end


section

namespace MO409299.FiveEdge

open Set Topology

theorem isClosed_closedStar (v : Vertex) : IsClosed (closedStar v) := by
  let fs := {i : Fin 45 // v ∈ triangle i}
  have h : closedStar v = ⋃ i : fs, ⋂ j : {j : Vertex // j ∉ triangle i.val},
      {x : Space | inclusion x j.val = 0} := by
    ext x
    simp [closedStar, fs]
  rw [h]
  apply isClosed_iUnion_of_finite
  intro i
  exact isClosed_iInter fun j => isClosed_eq ((continuous_apply j.val).comp continuous_inclusion)
    continuous_const

instance (v : Vertex) : CompactSpace (Link v) :=
  isCompact_iff_compactSpace.mp ((isClosed_eq ((continuous_apply v).comp continuous_inclusion)
    continuous_const).inter (isClosed_closedStar v)).isCompact

def vertexStar (v : Vertex) : Set Space := {x | 0 < inclusion x v}

theorem isOpen_vertexStar (v : Vertex) : IsOpen (vertexStar v) :=
  isOpen_lt continuous_const ((continuous_apply v).comp continuous_inclusion)

theorem vertexStar_subset (v : Vertex) : vertexStar v ⊆ closedStar v := by
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp x.property
  have hz (j : Vertex) (hj : j ∉ triangle i) : inclusion x j = 0 := mem_iInter.mp hi ⟨j,hj⟩
  exact ⟨i, by_contra fun hn => (ne_of_gt hx) (hz v hn), hz⟩

private def coneCoords (v : Vertex) (p : unitInterval × Link v) (j : Vertex) : ℝ :=
  (1 - (p.1 : ℝ)) * (if j = v then 1 else 0) + (p.1 : ℝ) * inclusion p.2.val j

def cone (v : Vertex) (p : unitInterval × Link v) : ↥(closedStar v) := by
  have hsum : (∑ j, inclusion p.2.val j) = 1 := p.2.val.val.property.2
  have hsimplex : coneCoords v p ∈ stdSimplex ℝ Vertex := by
    constructor
    · intro j
      unfold coneCoords
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr p.1.property.2) (by split <;> norm_num))
        (mul_nonneg p.1.property.1 (p.2.val.val.property.1 j))
    · simp [coneCoords, Finset.sum_add_distrib, ← Finset.mul_sum, hsum]
  have hs : ∃ i, v ∈ triangle i ∧ ∀ j ∉ triangle i, coneCoords v p j = 0 := by
    obtain ⟨i, hv, hi⟩ := p.2.property.2
    refine ⟨i,hv,fun j hj => ?_⟩
    simp [coneCoords, hi j hj, show j ≠ v from fun he => hj (he ▸ hv)]
  let a : stdSimplex ℝ Vertex := ⟨_, hsimplex⟩
  let b : Space := ⟨a, by
    obtain ⟨i,_,hi⟩ := hs
    exact mem_iUnion.mpr ⟨i, mem_iInter.mpr fun j => hi j.val j.property⟩⟩
  exact ⟨b, hs⟩

@[simp] theorem inclusion_cone (v : Vertex) (p : unitInterval × Link v) (j : Vertex) :
    inclusion (cone v p).val j =
    (1 - (p.1 : ℝ)) * (if j = v then 1 else 0) + (p.1 : ℝ) * inclusion p.2.val j := rfl

theorem continuous_cone (v : Vertex) : Continuous (cone v) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  apply continuous_pi
  intro j
  change Continuous (fun p : unitInterval × Link v => (1 - (p.1 : ℝ)) *
    (if j = v then 1 else 0 : ℝ) + (p.1 : ℝ) * inclusion p.2.val j)
  have ht : Continuous (fun p : unitInterval × Link v => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hx : Continuous (fun p : unitInterval × Link v => inclusion p.2.val j) :=
    (continuous_apply j).comp (continuous_inclusion.comp (continuous_subtype_val.comp continuous_snd))
  exact ((continuous_const.sub ht).mul continuous_const).add (ht.mul hx)

theorem surjective_cone (v : Vertex) (z : Link v) : Function.Surjective (cone v) := by
  intro x
  obtain ⟨i, hv, hi⟩ := x.property
  let a := inclusion x.val
  have hsum : ∑ j, a j = 1 := x.val.val.property.2
  have ha (j) : 0 ≤ a j := x.val.val.property.1 j
  have hav : a v ≤ 1 := stdSimplex.le_one x.val.val v
  have hmask : (∑ j, if j = v then 0 else a j) + a v = 1 := by
    rw [← hsum]
    simp [add_comm, Finset.sum_ite, Finset.filter_ne']
  by_cases h : a v = 1
  · refine ⟨(0,z), Subtype.ext (Subtype.ext (Subtype.ext (funext fun j => ?_)))⟩
    change inclusion (cone v (0,z)).val j = a j
    have hothers : ∀ j, j ≠ v → a j = 0 := by
      have hzero : (∑ j, if j = v then 0 else a j) = 0 := by linarith
      have he := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => show 0 ≤ (if j=v then 0 else a j)
        from by split <;> simp_all)).mp hzero
      intro j hj
      simpa [hj] using he j (Finset.mem_univ j)
    by_cases hj : j = v
    · simp [hj, h]
    · simp [hj, hothers j hj]
  · have hr : 0 < 1 - a v := sub_pos.mpr (lt_of_le_of_ne hav h)
    let r : unitInterval := ⟨1 - a v, hr.le, by linarith [ha v]⟩
    let b (j : Vertex) := (if j = v then 0 else a j) / (1 - a v)
    have hb : b ∈ stdSimplex ℝ Vertex := by
      refine ⟨fun j => div_nonneg (by split <;> first | exact le_rfl | exact ha j) hr.le, ?_⟩
      change ∑ j, (if j = v then 0 else a j) / (1 - a v) = 1
      rw [← Finset.sum_div, div_eq_one_iff_eq hr.ne']
      linarith
    have hb0 (j : Vertex) (hj : j ∉ triangle i) : b j = 0 := by
      have haz : a j = 0 := hi j hj
      simp [b, haz]
    let s : stdSimplex ℝ Vertex := ⟨b,hb⟩
    let p : Space := ⟨s, mem_iUnion.mpr ⟨i, mem_iInter.mpr fun j => hb0 j.val j.property⟩⟩
    let l : Link v := ⟨p, show b v = 0 by simp [b], i, hv, hb0⟩
    refine ⟨(r,l), Subtype.ext (Subtype.ext (Subtype.ext (funext fun j => ?_)))⟩
    change inclusion (cone v (r,l)).val j = a j
    rw [inclusion_cone]
    change (1 - (1 - a v)) * (if j = v then 1 else 0) + (1 - a v) * b j = a j
    by_cases hj : j = v
    · simp [b, hj]
    · simp [b, hj]
      field_simp

end MO409299.FiveEdge

end


section

namespace MO409299.FiveEdge

open Topology

/-- The barycentric coordinate at the vertex determines the cone parameter. -/
theorem cone_radius_eq {v : Vertex} {p q : unitInterval × Link v}
    (he : cone v p = cone v q) : p.1 = q.1 := by
  have hv := congrArg (fun x : ↥(closedStar v) => inclusion x.val v) he
  simp [p.2.property.1, q.2.property.1] at hv
  exact Subtype.ext hv

/-- At a nonzero radius the barycentric cone has a unique link point. -/
theorem cone_angle_eq {v : Vertex} {p q : unitInterval × Link v}
    (he : cone v p = cone v q) (hp : (p.1 : ℝ) ≠ 0) : p.2 = q.2 := by
  have hr := cone_radius_eq he
  refine Subtype.ext (Subtype.ext (Subtype.ext (funext fun j => ?_)))
  have hj := congrArg (fun x : ↥(closedStar v) => inclusion x.val j) he
  change inclusion (cone v p).val j = inclusion (cone v q).val j at hj
  rw [inclusion_cone, inclusion_cone, ← hr] at hj
  exact mul_left_cancel₀ hp (add_left_cancel hj)

/-- A continuous angular coordinate scaled by a continuous radial function
vanishing at zero descends to the closed simplicial star. -/
theorem exists_cone_coordinate (v : Vertex) (h : C(Link v,Circle)) (z : Link v)
    (R : ℝ → ℝ) (hR : Continuous R) (hR0 : R 0 = 0) :
    ∃ g : C(↥(closedStar v),ℂ), ∀ p : unitInterval × Link v,
      g (cone v p) = (R (p.1 : ℝ) : ℂ) * (h p.2 : ℂ) := by
  let π : C(unitInterval × Link v, ↥(closedStar v)) := ⟨cone v, continuous_cone v⟩
  let F : C(unitInterval × Link v, ℂ) :=
    ⟨fun p => (R (p.1 : ℝ) : ℂ) * (h p.2 : ℂ), by fun_prop⟩
  have hq : IsQuotientMap π :=
    IsQuotientMap.of_surjective_continuous (surjective_cone v z) π.continuous
  have hfac : Function.FactorsThrough F π := by
    intro p q he
    have hr := cone_radius_eq (show cone v p = cone v q from he)
    change (R (p.1 : ℝ) : ℂ) * (h p.2 : ℂ) = (R (q.1 : ℝ) : ℂ) * (h q.2 : ℂ)
    rw [← hr]
    by_cases hp : (p.1 : ℝ) = 0
    · simp [hp, hR0]
    · rw [cone_angle_eq (show cone v p = cone v q from he) hp]
  exact ⟨hq.lift F hfac, fun p => DFunLike.congr_fun (hq.lift_comp F hfac) p⟩

end MO409299.FiveEdge

end


section

namespace MO409299

open Set Complex

/-- Following the unit circle once changes a continuous logarithm by (2πi), so the
circle inclusion has no single-valued continuous logarithm. -/
theorem no_circle_log (L : Circle → ℂ) (hL : Continuous L)
    (h : ∀ z, Complex.exp (L z) = (z : ℂ)) : False := by
  let g : ℝ → ℂ := fun t ↦ L (Circle.exp t)
  let k : ℝ → ℂ := fun t ↦ (t : ℂ) * I + L 1
  have he : g = k := by
    refine Complex.isCoveringMap_exp.eq_of_comp_eq
      (hL.comp Circle.exp.continuous) (by dsimp [k]; fun_prop) ?_ (0 : ℝ) ?_
    · funext t
      apply Subtype.ext
      change Complex.exp (L (Circle.exp t)) = Complex.exp ((t : ℂ) * I + L 1)
      rw [h, Complex.exp_add, h, Circle.coe_one, mul_one]
      rfl
    · simp [g, k]
  have hperiod := congrFun he (2 * Real.pi)
  have himag := congrArg Complex.im hperiod
  simp [g, k] at himag

/-- The closed unit disk in the complex plane. -/
abbrev PlaneDisk := ↥(Metric.closedBall (0 : ℂ) 1)

/-- Inclusion of the unit circle into the closed disk. -/
def diskBoundary (z : Circle) : PlaneDisk :=
  ⟨z, Metric.sphere_subset_closedBall z.property⟩

theorem continuous_diskBoundary : Continuous diskBoundary :=
  continuous_subtype_val.subtype_mk _

/-- If the boundary values of a continuous map from the closed unit disk differ from
the boundary inclusion by less than one, the image contains zero. -/
theorem disk_hits_zero (f : PlaneDisk → ℂ) (hf : Continuous f)
    (hb : ∀ z : Circle, ‖f (diskBoundary z) - (z : ℂ)‖ < 1) :
    ∃ x, f x = 0 := by
  by_contra! hmiss
  let _ : ContractibleSpace PlaneDisk := Metric.contractibleSpace_closedBall zero_le_one
  let _ : LocallyPathConnectedSpace PlaneDisk := (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  let F : C(PlaneDisk, {w : ℂ // w ≠ 0}) := ⟨fun x ↦ ⟨f x, hmiss x⟩, hf.subtype_mk _⟩
  let a := diskBoundary 1
  obtain ⟨L, ⟨_, hL⟩, _⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts
    F a (Complex.log (f a)) (Subtype.ext (Complex.exp_log (hmiss a)))
  have hl (x : PlaneDisk) : Complex.exp (L x) = f x :=
    congrArg Subtype.val (congrFun hL x)
  let r : Circle → ℂ := fun z ↦ f (diskBoundary z) / (z : ℂ)
  have hr : Continuous r :=
    (hf.comp continuous_diskBoundary).div continuous_subtype_val Circle.coe_ne_zero
  have hrslit (z : Circle) : r z ∈ Complex.slitPlane := by
    apply Complex.ball_one_subset_slitPlane
    rw [Metric.mem_ball, dist_eq_norm]
    change ‖f (diskBoundary z) / (z : ℂ) - 1‖ < 1
    rw [div_sub_one (Circle.coe_ne_zero z), norm_div, Circle.norm_coe, div_one]
    exact hb z
  apply no_circle_log (fun z ↦ L (diskBoundary z) - Complex.log (r z))
  · apply (L.continuous.comp continuous_diskBoundary).sub
    exact continuous_iff_continuousAt.mpr fun z ↦ (continuousAt_clog (hrslit z)).comp hr.continuousAt
  · intro z
    rw [Complex.exp_sub, hl, Complex.exp_log (Complex.slitPlane_ne_zero (hrslit z))]
    change f (diskBoundary z) / (f (diskBoundary z) / (z : ℂ)) = (z : ℂ)
    field_simp [hmiss (diskBoundary z)]

/-- Boundary error at most δ guarantees coverage of the entire open disk of radius 1−δ. -/
theorem disk_image_covers (f : PlaneDisk → ℂ) (hf : Continuous f) (δ : ℝ)
    (hb : ∀ z : Circle, ‖f (diskBoundary z) - (z : ℂ)‖ ≤ δ) :
    Metric.ball 0 (1 - δ) ⊆ range f := by
  intro y hy
  have hy' : ‖y‖ < 1 - δ := by simpa using hy
  obtain ⟨x, hx⟩ := disk_hits_zero (fun x ↦ f x - y) (hf.sub continuous_const) (fun z ↦ by
    rw [sub_right_comm]
    exact (norm_sub_le _ _).trans_lt (by linarith [hb z]))
  exact ⟨x, sub_eq_zero.mp hx⟩

/-- A disk in an open neighborhood, with a continuous planar coordinate on the
neighborhood that agrees with the ordinary coordinate on the disk boundary. -/
structure DiskSheet (X : Type*) [MetricSpace X] where
  neighborhood : Set X
  open_neighborhood : IsOpen neighborhood
  disk : PlaneDisk → X
  continuous_disk : Continuous disk
  disk_subset : range disk ⊆ neighborhood
  coordinate : X → ℂ
  continuous_coordinate : ContinuousOn coordinate neighborhood
  boundary_coordinate : ∀ z : Circle, coordinate (disk (diskBoundary z)) = (z : ℂ)

/-- Fibres need be singletons only inside the given neighborhood. -/
def DiskSheet.isolatedTargets {X : Type*} [MetricSpace X] (s : DiskSheet X) : Set X :=
  {y | y ∈ s.neighborhood ∧ ‖s.coordinate y‖ < 1 / 2 ∧
       ∀ w ∈ s.neighborhood, s.coordinate w = s.coordinate y → w = y}

/-- For one fixed disk, a single uniform perturbation tolerance works at every isolated
target in the central half-disk. Other fibres can contain several points. -/
theorem DiskSheet.covers_isolatedTargets {X : Type*} [MetricSpace X] [CompactSpace X]
    (s : DiskSheet X) : ∃ ε > 0, ∀ f : X → X, Continuous f →
      (∀ x, dist (f x) x < ε) → s.isolatedTargets ⊆ range f := by
  obtain ⟨r, hr, hU⟩ := (isCompact_range s.continuous_disk).exists_cthickening_subset_open
    s.open_neighborhood s.disk_subset
  let K := Metric.cthickening r (range s.disk)
  have hK : IsCompact K := Metric.isClosed_cthickening.isCompact
  have hmem (x : PlaneDisk) : s.disk x ∈ K :=
    Metric.self_subset_cthickening _ (mem_range_self x)
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous (s.continuous_coordinate.mono hU)) (1 / 2) (by norm_num)
  refine ⟨min r δ, lt_min hr hδ, ?_⟩
  intro f hf hnear y hy
  have hfmem (x : PlaneDisk) : f (s.disk x) ∈ K :=
    Metric.mem_cthickening_of_dist_le _ _ _ _ (mem_range_self x)
      ((hnear _).le.trans (min_le_left _ _))
  let g := s.coordinate ∘ f ∘ s.disk
  have hg : Continuous g := s.continuous_coordinate.comp_continuous
    (hf.comp s.continuous_disk) (fun x ↦ hU (hfmem x))
  have hb (z : Circle) : ‖g (diskBoundary z) - (z : ℂ)‖ ≤ 1 / 2 := by
    rw [← s.boundary_coordinate z, ← dist_eq_norm]
    exact (hdist _ (hfmem _) _ (hmem _) ((hnear _).trans_le (min_le_right _ _))).le
  have hy' : s.coordinate y ∈ Metric.ball 0 (1 - 1 / 2) := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith [hy.2.1]
  obtain ⟨x, hx⟩ := disk_image_covers g hg (1 / 2) hb hy'
  exact ⟨s.disk x, hy.2.2 _ (hU (hfmem _)) hx⟩

/-- A finite family of disk neighborhoods suffices if its locally isolated central
fibres cover a dense set. The closed image of a near-identity map then covers all of X. -/
theorem epsilonSurjective_of_finite_diskSheets {X ι : Type*} [MetricSpace X] [CompactSpace X]
    [Fintype ι] [Nonempty ι] (s : ι → DiskSheet X)
    (hdense : Dense (⋃ i, (s i).isolatedTargets)) : EpsilonSurjective X := by
  classical
  choose ε hε hcover using fun i ↦ (s i).covers_isolatedTargets
  refine ⟨Finset.univ.inf' Finset.univ_nonempty ε, (Finset.lt_inf'_iff _).2 (fun i _ ↦ hε i), ?_⟩
  intro f hf hnear y
  have hd : Dense (range f) := hdense.mono (iUnion_subset fun i ↦ hcover i f hf
    (fun x ↦ (hnear x).trans_le (Finset.inf'_le ε (Finset.mem_univ i))))
  have hy := hd y
  rwa [(isCompact_range hf).isClosed.closure_eq] at hy

end MO409299

end


section

namespace MO409299

open Set Topology

/-- The polar parametrization of the closed unit disk. -/
noncomputable def polarDiskMap : C(unitInterval × Circle, PlaneDisk) where
  toFun p := ⟨((p.1 : ℝ) : ℂ) * (p.2 : ℂ), by
    rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Circle.norm_coe, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg p.1.2.1]
    exact p.1.2.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    fun_prop

private theorem polar_norm (r : unitInterval) (z : Circle) :
    ‖(polarDiskMap (r,z)).val‖ = (r : ℝ) := by
  change ‖((r : ℝ) : ℂ) * (z : ℂ)‖ = (r : ℝ)
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg r.2.1]

private theorem polar_surjective : Function.Surjective polarDiskMap := by
  intro w
  by_cases hw : (w : ℂ) = 0
  · refine ⟨(0,1), Subtype.ext ?_⟩
    change ((0 : ℝ) : ℂ) * ((1 : Circle) : ℂ) = (w : ℂ)
    simp [hw]
  have hn : ‖(w : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  have hnc : (‖(w : ℂ)‖ : ℂ) ≠ 0 := by exact_mod_cast hn
  let r : unitInterval := ⟨‖(w : ℂ)‖, norm_nonneg _,
    by simpa only [Metric.mem_closedBall, dist_zero_right] using w.property⟩
  let z : Circle := ⟨(w : ℂ) / (‖(w : ℂ)‖ : ℂ), by
    apply mem_sphere_zero_iff_norm.mpr
    simp [Complex.norm_real, hn]⟩
  exact ⟨(r,z), Subtype.ext (show (‖(w : ℂ)‖ : ℂ) * ((w : ℂ) / (‖(w : ℂ)‖ : ℂ)) = (w : ℂ)
    by field_simp)⟩

/-- A continuous polar family which is constant at radius zero gives a
continuous map of the disk with the specified boundary. -/
theorem exists_disk_of_polar {X : Type*} [TopologicalSpace X]
    (F : unitInterval × Circle → X) (hF : Continuous F)
    (hzero : ∀ a b : Circle, F (0,a) = F (0,b)) :
    ∃ d : C(PlaneDisk,X), (∀ z : Circle, d (diskBoundary z) = F (1,z)) ∧
      range d ⊆ range F := by
  let G : C(unitInterval × Circle, X) := ⟨F, hF⟩
  have hfac : Function.FactorsThrough G polarDiskMap := by
    rintro ⟨r,z⟩ ⟨s,w⟩ he
    have hrs : r = s := Subtype.ext (by
      rw [← polar_norm r z, ← polar_norm s w, he])
    subst s
    by_cases hr : r = 0
    · subst r
      exact hzero z w
    have hrc : ((r : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (fun h : (r : ℝ) = 0 => hr (Subtype.ext h))
    have he' : ((r : ℝ) : ℂ) * (z : ℂ) = ((r : ℝ) : ℂ) * (w : ℂ) :=
      congrArg Subtype.val he
    have hzw : z = w := Subtype.ext (mul_left_cancel₀ hrc he')
    rw [hzw]
  have hq := IsQuotientMap.of_surjective_continuous polar_surjective polarDiskMap.continuous
  let d := hq.lift G hfac
  have hcomp (p : unitInterval × Circle) : d (polarDiskMap p) = F p :=
    DFunLike.congr_fun (hq.lift_comp G hfac) p
  refine ⟨d, fun z => ?_, ?_⟩
  · have hb : polarDiskMap (1,z) = diskBoundary z := Subtype.ext (by
      change ((1 : ℝ) : ℂ) * (z : ℂ) = (z : ℂ)
      simp)
    rw [← hb, hcomp]
  · rintro y ⟨w,rfl⟩
    obtain ⟨p,rfl⟩ := polar_surjective w
    exact ⟨p,(hcomp p).symm⟩

end MO409299

end


section

namespace MO409299.FiveEdge

open Set Topology

/-- The central three quarters of each barycentric ray are mapped inside the half disk.
The ray crosses the unit circle before reaching the boundary of the star. -/
private noncomputable def radius (r : ℝ) : ℝ := max (r / 2) (5*r - 27/8)

private theorem continuous_radius : Continuous radius := by unfold radius; fun_prop
private theorem radius_zero : radius 0 = 0 := by norm_num [radius]
private theorem radius_boundary : radius (7/8) = 1 := by norm_num [radius]
private theorem radius_strictMono : StrictMono radius := by
  intro a b hab
  simp only [radius, max_def]
  split <;> split <;> linarith

private theorem radius_small {r : ℝ} (hr : r < 3/4) : radius r < 1/2 := by
  rw [radius, max_lt_iff]
  constructor <;> linarith

private noncomputable def scaleRadius (t : unitInterval) : unitInterval :=
  ⟨7/8 * (t:ℝ), mul_nonneg (by norm_num) t.property.1, by linarith [t.property.2]⟩

private theorem cone_center_coord (v : Vertex) (p : unitInterval × Link v) :
    inclusion (cone v p).val v = 1 - (p.1:ℝ) := by
  simp [p.2.property.1]

private theorem cone_apex (v : Vertex) (a b : Link v) : cone v (0,a) = cone v (0,b) := by
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  funext j
  change inclusion (cone v (0,a)).val j = inclusion (cone v (0,b)).val j
  simp

/-- Construct a radial disk sheet about a vertex. An injective fibre over every
interior point of the selected link edge isolates all the indicated face targets. -/
theorem diskSheet_of_link (i : Fin 45) (v : Vertex) (hv : v ∈ triangle i)
    (h : C(Link v,Circle)) (c : C(Circle,Link v)) (hsec : ∀ u, h (c u) = u)
    (hunique : ∀ a : Link v, (∀ j ∈ (triangle i).erase v, 0 < inclusion a.val j) →
      ∀ b : Link v, h b = h a → b = a) :
    ∃ s : DiskSheet Space, ∀ y : Space, (∀ j ∈ triangle i, 0 < inclusion y j) →
      1/4 < inclusion y v → y ∈ s.isolatedTargets := by
  classical
  obtain ⟨g, hg⟩ := exists_cone_coordinate v h (c 1) radius continuous_radius radius_zero
  let coord (y : Space) : ℂ := if hy : y ∈ closedStar v then g ⟨y,hy⟩ else 0
  have hcoord (p : unitInterval × Link v) :
      coord (cone v p).val = (radius (p.1:ℝ) : ℂ) * (h p.2 : ℂ) := by
    simpa only [coord, dif_pos (cone v p).property] using hg p
  have hnorm (p : unitInterval × Link v) : ‖coord (cone v p).val‖ = radius (p.1:ℝ) := by
    have hnonneg := radius_strictMono.monotone p.1.property.1
    rw [radius_zero] at hnonneg
    rw [hcoord, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hnonneg]
  have hcoord_cont : ContinuousOn coord (vertexStar v) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let inc (y : vertexStar v) : ↥(closedStar v) := ⟨y.val,vertexStar_subset v y.property⟩
    have hinc : Continuous inc := continuous_subtype_val.subtype_mk _
    refine (g.continuous.comp hinc).congr fun y => ?_
    change g (inc y) = coord y.val
    simp [coord, inc, vertexStar_subset v y.property]
  let F (p : unitInterval × Circle) : Space := (cone v (scaleRadius p.1,c p.2)).val
  have hscale : Continuous scaleRadius := by
    apply Continuous.subtype_mk
    change Continuous (fun t : unitInterval => 7/8 * (t:ℝ))
    fun_prop
  have hF : Continuous F := continuous_subtype_val.comp ((continuous_cone v).comp
    ((hscale.comp continuous_fst).prodMk (c.continuous.comp continuous_snd)))
  have hs0 : scaleRadius 0 = 0 := Subtype.ext (by simp [scaleRadius])
  have hs1 : (scaleRadius 1 : ℝ) = 7/8 := by simp [scaleRadius]
  have hF0 (a b : Circle) : F (0,a) = F (0,b) := by
    change (cone v (scaleRadius 0,c a)).val = (cone v (scaleRadius 0,c b)).val
    rw [hs0, cone_apex v (c a) (c b)]
  obtain ⟨d, hboundary, hrange⟩ := exists_disk_of_polar F hF hF0
  have hdisk : range d ⊆ vertexStar v := hrange.trans (by
    rintro _ ⟨p,rfl⟩
    change 0 < inclusion (cone v (scaleRadius p.1,c p.2)).val v
    rw [cone_center_coord]
    change 0 < 1 - 7/8 * (p.1:ℝ)
    linarith [p.1.property.2])
  have hbd (u : Circle) : coord (d (diskBoundary u)) = (u:ℂ) := by
    rw [hboundary]
    change coord (cone v (scaleRadius 1,c u)).val = (u:ℂ)
    rw [hcoord]
    simp only [hs1, hsec, radius_boundary, Complex.ofReal_one, one_mul]
  refine ⟨⟨vertexStar v, isOpen_vertexStar v, d, d.continuous, hdisk, coord, hcoord_cont, hbd⟩, ?_⟩
  intro y hy hcy
  have hyU : y ∈ vertexStar v := hy v hv
  obtain ⟨p, hp⟩ := surjective_cone v (c 1) ⟨y, vertexStar_subset v hyU⟩
  have hpy : (cone v p).val = y := congrArg Subtype.val hp
  refine ⟨hyU, ?_, ?_⟩
  · change ‖coord y‖ < 1/2
    rw [← hpy, hnorm]
    apply radius_small
    rw [← hpy, cone_center_coord] at hcy
    linarith
  · intro w hw he
    change coord w = coord y at he
    obtain ⟨q,hq⟩ := surjective_cone v (c 1) ⟨w, vertexStar_subset v hw⟩
    have hqw : (cone v q).val = w := congrArg Subtype.val hq
    rw [← hqw, ← hpy] at he ⊢
    have hrad : radius (q.1:ℝ) = radius (p.1:ℝ) := by
      simpa only [hnorm] using congrArg (fun z : ℂ => ‖z‖) he
    have ht : q.1 = p.1 := Subtype.ext (radius_strictMono.injective hrad)
    by_cases hp0 : p.1 = 0
    · have hq0 := ht.trans hp0
      have eq0q : q = (0,q.2) := Prod.ext hq0 rfl
      have eq0p : (0,p.2) = p := Prod.ext hp0.symm rfl
      exact congrArg Subtype.val ((congrArg (cone v) eq0q).trans
        ((cone_apex v q.2 p.2).trans (congrArg (cone v) eq0p)))
    have hpPos : 0 < (p.1:ℝ) := lt_of_le_of_ne p.1.property.1 (fun heq => hp0 (Subtype.ext heq.symm))
    have hpos : 0 < radius (p.1:ℝ) := radius_zero ▸ radius_strictMono hpPos
    have hu : h q.2 = h p.2 := by
      rw [hcoord, hcoord, hrad] at he
      exact Subtype.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne') he)
    have ha (j : Vertex) (hj : j ∈ (triangle i).erase v) : 0 < inclusion p.2.val j := by
      obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hj
      have hyj := hy j hmem
      rw [← hpy, inclusion_cone] at hyj
      simp only [if_neg hne,mul_zero,zero_add] at hyj
      exact pos_of_mul_pos_right hyj hpPos.le
    have hqp : q = p := Prod.ext ht (hunique p.2 ha q.2 hu)
    rw [hqp]

end MO409299.FiveEdge

end


section

namespace MO409299

universe u

open Set Topology
open OMA.S_mo_409299

/-- A closed copy of a metric ANR retracts from an open neighborhood in each
metric ambient space. -/
def IsMetricANR (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ (Y : Type u) [MetricSpace Y] (e : X → Y), IsClosedEmbedding e →
    ∃ U : Set Y, IsOpen U ∧ ∃ hU : ∀ x, e x ∈ U,
      ∃ r : U → X, Continuous r ∧ ∀ x, r ⟨e x, hU x⟩ = x

/-- Contract the neighborhood retraction to a constant across a collar
separating the embedded copy from the boundary of its neighborhood. -/
theorem metricAR_of_ANR_contraction {X : Type u} [TopologicalSpace X]
    (hANR : IsMetricANR X) (p : X) (H : unitInterval × X → X) (hH : Continuous H)
    (h0 : ∀ x, H (0, x) = p) (h1 : ∀ x, H (1, x) = x) : IsMetricAR X := by
  classical
  intro Y _ e he
  obtain ⟨U, hUopen, hU, r, hr, hfix⟩ := hANR Y e he
  have heU : range e ⊆ U := range_subset_iff.mpr hU
  obtain ⟨W, hWopen, heW, hWU⟩ := normal_exists_closure_subset he.isClosed_range hUopen heU
  have hdisj : Disjoint Wᶜ (range e) := disjoint_left.mpr fun _ h h' ↦ h (heW h')
  obtain ⟨g, hg0, hg1, hbounds⟩ :=
    exists_continuous_zero_one_of_isClosed hWopen.isClosed_compl he.isClosed_range hdisj
  let t : Y → unitInterval := fun y ↦ ⟨g y, hbounds y⟩
  have ht : Continuous t := g.continuous.subtype_mk _
  let F : Y → X := fun y ↦ if hy : y ∈ U then H (t y, r ⟨y, hy⟩) else p
  have hFU : ContinuousOn F U := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hres : U.domRestrict F = fun y : U ↦ H (t y, r y) := by
      funext y
      simp [Set.domRestrict, F, y.property]
    rw [hres]
    exact hH.comp ((ht.comp continuous_subtype_val).prodMk hr)
  have hFW (y : Y) (hy : y ∉ W) : F y = p := by
    have ht0 : t y = 0 := Subtype.ext (hg0 hy)
    by_cases hyU : y ∈ U
    · simp [F, hyU, ht0, h0]
    · simp [F, hyU]
  refine ⟨F, continuous_iff_continuousAt.mpr ?_, ?_⟩
  · intro y
    by_cases hy : y ∈ U
    · exact (hFU y hy).continuousAt (hUopen.mem_nhds hy)
    · have hout : y ∈ (closure W)ᶜ := fun h ↦ hy (hWU h)
      apply (continuousAt_const (y := p)).congr_of_eventuallyEq
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hout] with z hz
      exact hFW z (fun h ↦ hz (subset_closure h))
  · intro x
    have ht1 : t (e x) = 1 := Subtype.ext (hg1 (mem_range_self x))
    simp [F, hU x, ht1, h1, hfix]

end MO409299

end


section

namespace MO409299.FiveEdge

open Set Topology
open OMA.S_mo_409299

/-- Every relatively open part of the five-edge realization has the metric ANR property. -/
theorem open_metricANR (V : Set Space) (hV : IsOpen V) (Y : Type*) [MetricSpace Y]
    (e : V → Y) (he : IsClosedEmbedding e) :
    ∃ U : Set Y, IsOpen U ∧ ∃ hU : ∀ x, e x ∈ U,
      ∃ r : U → V, Continuous r ∧ ∀ x, r ⟨e x, hU x⟩ = x := by
  let coord : C(V, Ambient) := ⟨fun x ↦ inclusion x.val, continuous_inclusion.comp continuous_subtype_val⟩
  obtain ⟨F, hF⟩ := ContinuousMap.exists_extension' he coord
  have hExt (x : V) : F (e x) = inclusion x.val := congrFun hF x
  let T : Set Ambient := Subtype.val '' (neighborhoodRetraction ⁻¹' V)
  have hT : IsOpen T := isOpen_retractDomain.isOpenMap_subtype_val _
    (hV.preimage continuous_neighborhoodRetraction)
  have hTD : T ⊆ retractDomain := by
    rintro _ ⟨z, _, rfl⟩
    exact z.property
  let U := F ⁻¹' T
  have hU (x : V) : e x ∈ U := by
    change F (e x) ∈ T
    rw [hExt]
    refine ⟨⟨inclusion x.val, inclusion_mem_domain x.val⟩, ?_, rfl⟩
    change neighborhoodRetraction ⟨inclusion x.val, inclusion_mem_domain x.val⟩ ∈ V
    rw [neighborhoodRetraction_inclusion]
    exact x.property
  let G : U → retractDomain := fun y ↦ ⟨F y, hTD y.property⟩
  have hG : Continuous G := (F.continuous.comp continuous_subtype_val).subtype_mk _
  have hmem (y : U) : neighborhoodRetraction (G y) ∈ V := by
    obtain ⟨z, hz, hzy⟩ := y.property
    have h : z = G y := Subtype.ext hzy
    exact h ▸ hz
  refine ⟨U, hT.preimage F.continuous, hU, fun y ↦ ⟨neighborhoodRetraction (G y), hmem y⟩,
    (continuous_neighborhoodRetraction.comp hG).subtype_mk _, ?_⟩
  intro x
  apply Subtype.ext
  have hx : G ⟨e x, hU x⟩ = ⟨inclusion x.val, inclusion_mem_domain x.val⟩ := Subtype.ext (hExt x)
  exact (congrArg neighborhoodRetraction hx).trans (neighborhoodRetraction_inclusion x.val)

/-- The open star of the smallest simplex containing p. -/
def pointStar (p : Space) : Set Space :=
  ⋂ j : {j : Vertex // 0 < inclusion p j}, {q : Space | 0 < inclusion q j}

theorem mem_pointStar {p q : Space} :
    q ∈ pointStar p ↔ ∀ j, 0 < inclusion p j → 0 < inclusion q j := by
  simp [pointStar]

theorem isOpen_pointStar (p : Space) : IsOpen (pointStar p) :=
  isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const ((continuous_apply j.val).comp continuous_inclusion)

def starBall (p : Space) (r : ℝ) : Set Space := pointStar p ∩ Metric.ball p r

theorem isOpen_starBall (p : Space) (r : ℝ) : IsOpen (starBall p r) :=
  (isOpen_pointStar p).inter Metric.isOpen_ball

theorem center_mem_starBall (p : Space) {r : ℝ} (hr : 0 < r) : p ∈ starBall p r :=
  ⟨mem_pointStar.mpr fun _ h ↦ h, Metric.mem_ball_self hr⟩

noncomputable def interpolate (p q : Space) (t : unitInterval) : Ambient :=
  (1 - (t : ℝ)) • inclusion p + (t : ℝ) • inclusion q

theorem interpolate_simplex (p q : Space) (t : unitInterval) :
    interpolate p q t ∈ stdSimplex ℝ Vertex :=
  (convex_stdSimplex ℝ Vertex) p.val.property q.val.property
    (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)

/-- When the support of p is contained in that of q, both are in any facet containing q. -/
noncomputable def segmentPoint (p q : Space) (hq : q ∈ pointStar p) (t : unitInterval) : Space := by
  let s : stdSimplex ℝ Vertex := ⟨interpolate p q t, interpolate_simplex p q t⟩
  refine ⟨s, ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp q.property
  refine mem_iUnion.mpr ⟨i, mem_iInter.mpr fun j ↦ ?_⟩
  have hq0 : inclusion q j = 0 := mem_iInter.mp hi j
  have hp0 : inclusion p j = 0 := le_antisymm (le_of_not_gt fun hpos ↦
    (mem_pointStar.mp hq j hpos).ne' hq0) (p.val.property.1 j)
  change (1 - (t : ℝ)) * inclusion p j + (t : ℝ) * inclusion q j = 0
  rw [hp0, hq0, mul_zero, mul_zero, add_zero]

theorem segmentPoint_mem (p : Space) {r : ℝ} (hr : 0 < r) (q : starBall p r) (t : unitInterval) :
    segmentPoint p q q.property.1 t ∈ starBall p r := by
  refine ⟨mem_pointStar.mpr fun j hj ↦ ?_, ?_⟩
  · exact (convex_Ioi (0 : ℝ)) hj (mem_pointStar.mp q.property.1 j hj)
      (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)
  · change interpolate p q t ∈ Metric.ball (inclusion p) r
    exact (convex_ball (inclusion p) r) (Metric.mem_ball_self hr) q.property.2
      (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)

/-- Straight-line contraction of a relatively open neighborhood of an arbitrary point,
including the singular edges and their vertices. -/
theorem starBall_contraction (p : Space) {r : ℝ} (hr : 0 < r) :
    ∃ (H : unitInterval × starBall p r → starBall p r), Continuous H ∧
      (∀ q, H (0, q) = ⟨p, center_mem_starBall p hr⟩) ∧ (∀ q, H (1, q) = q) := by
  let H : unitInterval × starBall p r → starBall p r :=
    fun z ↦ ⟨segmentPoint p z.2.val z.2.property.1 z.1, segmentPoint_mem p hr z.2 z.1⟩
  refine ⟨H, ?_, ?_, ?_⟩
  · apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    change Continuous (fun z : unitInterval × starBall p r ↦
      (1 - (z.1 : ℝ)) • inclusion p + (z.1 : ℝ) • inclusion z.2.val)
    have ht : Continuous (fun z : unitInterval × starBall p r => (z.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub ht).smul continuous_const).add
      (ht.smul (continuous_inclusion.comp (continuous_subtype_val.comp continuous_snd)))
  · intro q
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    change interpolate p q 0 = inclusion p
    simp [interpolate]
  · intro q
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    change interpolate p q 1 = inclusion q.val
    simp [interpolate]

/-- Every point of the explicit polyhedron has a neighborhood basis of open metric
absolute retracts. -/
theorem locallyMetricAR : IsLocallyMetricAR Space := by
  intro p U hU hp
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU p hp
  obtain ⟨H, hH, hzero, hone⟩ := starBall_contraction p hr
  exact ⟨starBall p r, isOpen_starBall p r, center_mem_starBall p hr,
    (inter_subset_right.trans hball),
    MO409299.metricAR_of_ANR_contraction (open_metricANR _ (isOpen_starBall p r))
      ⟨p, center_mem_starBall p hr⟩ H hH hzero hone⟩

/-- A global contraction of this realization suffices for the global AR conclusion. -/
theorem metricAR_of_contraction (p : Space) (H : unitInterval × Space → Space)
    (hH : Continuous H) (hzero : ∀ x, H (0, x) = p) (hone : ∀ x, H (1, x) = x) :
    IsMetricAR Space :=
  MO409299.metricAR_of_ANR_contraction metricANR p H hH hzero hone

end MO409299.FiveEdge

end


section

namespace MO409299.FiveEdge

open Set Topology

/-- Relative interior of one of the 45 triangular facets. -/
def faceInterior (i : Fin 45) : Set Space :=
  {x | (∀ j ∉ triangle i, inclusion x j = 0) ∧ (∀ j ∈ triangle i, 0 < inclusion x j)}

abbrev Corner := {p : Fin 45 × Vertex // p.2 ∈ triangle p.1}

/-- Interior points whose indicated vertex has more than one quarter of the mass. -/
def cornerRegion (c : Corner) : Set Space :=
  faceInterior c.val.1 ∩ {x | 1 / 4 < inclusion x c.val.2}

noncomputable def faceCenter (i : Fin 45) : Space := by
  let z : Ambient := fun j => if j ∈ triangle i then 1 / 3 else 0
  have hz : z ∈ stdSimplex ℝ Vertex := by
    constructor
    · intro j
      simp only [z]
      split <;> norm_num
    · simp [z, triangle_card]
  refine ⟨⟨z, hz⟩, mem_iUnion.mpr ⟨i, mem_iInter.mpr fun j => ?_⟩⟩
  exact if_neg j.property

theorem faceCenter_coord (i : Fin 45) (j : Vertex) :
    inclusion (faceCenter i) j = if j ∈ triangle i then 1/3 else 0 := rfl

private theorem exists_large_coord {x : Space} {i : Fin 45}
    (hx : ∀ j ∉ triangle i, inclusion x j = 0) :
    ∃ v ∈ triangle i, 1 / 4 < inclusion x v := by
  by_contra! ht
  have htotal : ∑ j ∈ triangle i, inclusion x j = 1 := by
    calc
      _ = ∑ j, inclusion x j := Finset.sum_subset (Finset.subset_univ _)
        (fun j _ hj => hx j hj)
      _ = 1 := x.val.property.2
  have bound := Finset.sum_le_sum (s := triangle i) (fun j hj => ht j hj)
  rw [htotal] at bound
  norm_num [triangle_card] at bound

theorem dense_faceInteriors : Dense (⋃ i, faceInterior i) := by
  intro x
  obtain ⟨i, hi⟩ := mem_iUnion.mp x.property
  have hx (j : Vertex) (hj : j ∉ triangle i) : inclusion x j = 0 := mem_iInter.mp hi ⟨j, hj⟩
  have hstar : faceCenter i ∈ pointStar x := by
    apply mem_pointStar.mpr
    intro j hj
    have hin : j ∈ triangle i := by
      by_contra hnot
      exact hj.ne' (hx j hnot)
    rw [faceCenter_coord, if_pos hin]
    norm_num
  let path (t : unitInterval) : Space := segmentPoint x (faceCenter i) hstar t
  have hpath : Continuous path := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    change Continuous (fun t : unitInterval =>
      (1 - (t : ℝ)) • inclusion x + (t : ℝ) • inclusion (faceCenter i))
    fun_prop
  have he (t : unitInterval) (j : Vertex) : inclusion (path t) j =
      (1 - (t : ℝ)) * inclusion x j + (t : ℝ) * inclusion (faceCenter i) j := rfl
  have hzero : path 0 = x := by
    apply Subtype.ext
    apply Subtype.ext
    funext j
    change inclusion (path 0) j = inclusion x j
    rw [he]
    simp
  have ht : (0 : unitInterval) ∈ closure (Ioi 0) := by
    have h01 : (0 : unitInterval) < 1 := by change (0 : ℝ) < 1; norm_num
    rw [closure_Ioi' (show (Ioi (0 : unitInterval)).Nonempty from ⟨1, h01⟩)]
    exact (show (0 : unitInterval) ≤ 0 from le_rfl)
  rw [← hzero]
  apply map_mem_closure hpath ht
  intro t ht
  apply mem_iUnion.mpr
  refine ⟨i, ?_, ?_⟩
  · intro j hj
    rw [he, hx j hj, faceCenter_coord, if_neg hj]
    ring
  · intro j hj
    rw [he, faceCenter_coord, if_pos hj]
    have ht' : 0 < (t : ℝ) := ht
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.property.2)
      (x.val.property.1 j)) (mul_pos ht' (by norm_num))

theorem dense_cornerRegions : Dense (⋃ c : Corner, cornerRegion c) := by
  apply dense_faceInteriors.mono
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  obtain ⟨v, hv, hlarge⟩ := exists_large_coord hi.1
  exact mem_iUnion.mpr ⟨⟨(i,v), hv⟩, hi, hlarge⟩

/-- The local disk construction only has to isolate the open part of each
triangle near its chosen vertex. Compactness and density supply the edges. -/
theorem epsilonSurjective_of_cornerSheets
    (sheet : Corner → MO409299.DiskSheet Space)
    (covers : ∀ c, cornerRegion c ⊆ (sheet c).isolatedTargets) :
    MO409299.EpsilonSurjective Space := by
  classical
  have : Nonempty Corner := ⟨⟨(0,18), by decide⟩⟩
  apply MO409299.epsilonSurjective_of_finite_diskSheets sheet
  exact dense_cornerRegions.mono (iUnion_mono covers)

end MO409299.FiveEdge

end


section

namespace MO409299.FiveEdge

/-- The finite complex forces every sufficiently small perturbation of its identity
to be surjective. Each triangle corner supplies a disk sheet, and together the
isolated targets of these sheets are dense. -/
theorem epsilonSurjective : MO409299.EpsilonSurjective Space := by
  classical
  have corner (c : Corner) : ∃ s : DiskSheet Space, cornerRegion c ⊆ s.isolatedTargets := by
    obtain ⟨h, a, hs, hu⟩ := link_circle_at_corner c.1.1 c.1.2 c.2
    obtain ⟨s, hcov⟩ := diskSheet_of_link c.1.1 c.1.2 c.2 h a hs hu
    exact ⟨s, fun _ hy => hcov _ hy.1.2 hy.2⟩
  choose sheets h using corner
  exact epsilonSurjective_of_cornerSheets sheets h

end MO409299.FiveEdge

end


section

namespace MO409299.FiveEdge

open Set Topology
abbrev Angle := AddCircle (1 : ℝ)

/-- The k-th of n equal closed arcs, parametrized counterclockwise. -/
noncomputable def anglePiece {n : ℕ} (k : Fin n) (u : unitInterval) : Angle :=
  (((k.val : ℝ) + (u : ℝ)) / (n : ℝ) : ℝ)

noncomputable abbrev sectorAngle := @anglePiece 15
noncomputable abbrev outerAngle := @anglePiece 3

theorem continuous_anglePiece {n : ℕ} :
    Continuous (fun p : Fin n × unitInterval ↦ anglePiece p.1 p.2) := by
  apply continuous_prod_of_discrete_left.mpr
  intro k
  apply (AddCircle.continuous_mk' (1 : ℝ)).comp
  change Continuous (fun u : unitInterval ↦ ((k.val : ℝ) + (u : ℝ)) / n)
  fun_prop

theorem anglePiece_surjective {n : ℕ} [NeZero n] :
    Function.Surjective (fun p : Fin n × unitInterval ↦ anglePiece p.1 p.2) := by
  intro x
  obtain ⟨a, ha, rfl⟩ := AddCircle.eq_coe_Ico x
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  let k := ⌊(n : ℝ) * a⌋₊
  have hna := mul_nonneg hn.le ha.1
  have hk : k < n := (Nat.floor_lt hna).mpr (by nlinarith [ha.2])
  have hl : (k : ℝ) ≤ (n : ℝ) * a := Nat.floor_le hna
  have hu : (n : ℝ) * a < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  use (⟨k, hk⟩, ⟨(n : ℝ) * a - (k : ℝ), by constructor <;> linarith⟩)
  apply congrArg (fun t : ℝ ↦ (t : Angle))
  change ((k : ℝ) + ((n : ℝ) * a - (k : ℝ))) / n = a
  field_simp
  ring

theorem anglePiece_isQuotientMap {n : ℕ} [NeZero n] :
    IsQuotientMap (fun p : Fin n × unitInterval ↦ anglePiece p.1 p.2) :=
  .of_surjective_continuous anglePiece_surjective continuous_anglePiece

theorem sectorAngle_surjective :
    Function.Surjective (fun p : Fin 15 × unitInterval ↦ sectorAngle p.1 p.2) :=
  anglePiece_surjective

/-- On the normalized interval, only zero and one are additionally identified. -/
private theorem angle_eq_cases {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (h : (x : Angle) = y) : x = y ∨ x = 0 ∧ y = 1 ∨ x = 1 ∧ y = 0 := by
  have hz : ((x - y : ℝ) : Angle) = 0 := by rw [AddCircle.coe_sub, h, sub_self]
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff _).mp hz
  rw [zsmul_eq_mul, mul_one] at hm
  have h1 : (-1 : ℝ) ≤ (m : ℝ) := by linarith [hx.1, hy.2]
  have h2 : (m : ℝ) ≤ (1 : ℝ) := by linarith [hx.2, hy.1]
  have hm1 : -1 ≤ m := by exact_mod_cast h1
  have hm2 : m ≤ 1 := by exact_mod_cast h2
  interval_cases m <;> norm_num at hm <;> grind [hx.1, hx.2, hy.1, hy.2]

def nextArc {n : ℕ} (k : Fin n) : Fin n :=
  ⟨(k.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩

private theorem piece_lift_mem {n : ℕ} (k : Fin n) (u : unitInterval) :
    ((k.val : ℝ) + (u : ℝ)) / n ∈ Icc (0 : ℝ) 1 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.zero_lt_of_lt k.isLt)
  have hk : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
  exact ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) u.property.1) hn.le,
    (div_le_iff₀ hn).2 (by linarith [u.property.2])⟩

@[simp] theorem anglePiece_end {n : ℕ} (k : Fin n) :
    anglePiece k 1 = anglePiece (nextArc k) 0 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt k.isLt)
  change ((((k.val : ℝ) + 1) / n : ℝ) : Angle) =
    ((((((k.val + 1) % n : ℕ) : ℝ) + 0) / n : ℝ) : Angle)
  rw [add_zero]
  rcases lt_or_eq_of_le (Nat.succ_le_iff.mpr k.isLt) with h | h
  · rw [Nat.mod_eq_of_lt h, Nat.cast_succ]
  · change k.val + 1 = n at h
    have h' : (k.val : ℝ) + 1 = n := by exact_mod_cast h
    rw [h', div_self hn, AddCircle.coe_period, h, Nat.mod_self]
    simp

private theorem nextArc_of_succ_eq {n : ℕ} (k l : Fin n) (h : k.val + 1 = l.val) :
    nextArc k = l := Fin.ext (by simp [nextArc, h, Nat.mod_eq_of_lt l.isLt])

private theorem nextArc_of_last {n : ℕ} (k l : Fin n) (hk : k.val + 1 = n) (hl : l.val = 0) :
    nextArc k = l := Fin.ext (by simp [nextArc, hk, hl])

/-- The only repeated points of the arc presentation are the glued consecutive endpoints. -/
theorem anglePiece_eq_iff {n : ℕ} {k l : Fin n} {u v : unitInterval} :
    anglePiece k u = anglePiece l v ↔
      (k = l ∧ u = v) ∨ (nextArc k = l ∧ u = 1 ∧ v = 0) ∨
        (nextArc l = k ∧ u = 0 ∧ v = 1) := by
  constructor
  · intro he
    have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.zero_lt_of_lt k.isLt)
    have hkmax : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
    have hlmax : (l.val : ℝ) + 1 ≤ n := by exact_mod_cast l.isLt
    obtain he | ⟨hx, hy⟩ | ⟨hx, hy⟩ :=
      angle_eq_cases (piece_lift_mem k u) (piece_lift_mem l v) he
    · have hs := (div_left_inj' hn.ne').mp he
      rcases lt_trichotomy k.val l.val with h | h | h
      · have hd : (k.val : ℝ) + 1 ≤ l.val := by exact_mod_cast h
        have hd' : (k.val : ℝ) + 1 = l.val := by linarith [u.property.2, v.property.1]
        exact Or.inr (Or.inl ⟨nextArc_of_succ_eq k l (by exact_mod_cast hd'),
          Subtype.ext (by change (u : ℝ) = 1; linarith [v.property.1, u.property.2]),
          Subtype.ext (by change (v : ℝ) = 0; linarith [v.property.1, u.property.2])⟩)
      · exact Or.inl ⟨Fin.ext h, Subtype.ext (add_left_cancel (h ▸ hs))⟩
      · have hd : (l.val : ℝ) + 1 ≤ k.val := by exact_mod_cast h
        have hd' : (l.val : ℝ) + 1 = k.val := by linarith [u.property.1, v.property.2]
        exact Or.inr (Or.inr ⟨nextArc_of_succ_eq l k (by exact_mod_cast hd'),
          Subtype.ext (by change (u : ℝ) = 0; linarith [u.property.1, v.property.2]),
          Subtype.ext (by change (v : ℝ) = 1; linarith [u.property.1, v.property.2])⟩)
    · have hk := (div_eq_iff hn.ne').mp hx
      have hl := (div_eq_iff hn.ne').mp hy
      have hk0 : (k.val : ℝ) = 0 := by linarith [u.property.1, Nat.cast_nonneg (α := ℝ) k.val]
      have hl1 : (l.val : ℝ) + 1 = n := by linarith [v.property.2]
      exact Or.inr (Or.inr ⟨nextArc_of_last l k (by exact_mod_cast hl1) (by exact_mod_cast hk0),
        Subtype.ext (by change (u : ℝ) = 0; linarith),
        Subtype.ext (by change (v : ℝ) = 1; linarith)⟩)
    · have hk := (div_eq_iff hn.ne').mp hx
      have hl := (div_eq_iff hn.ne').mp hy
      have hl0 : (l.val : ℝ) = 0 := by linarith [v.property.1, Nat.cast_nonneg (α := ℝ) l.val]
      have hk1 : (k.val : ℝ) + 1 = n := by linarith [u.property.2]
      exact Or.inr (Or.inl ⟨nextArc_of_last k l (by exact_mod_cast hk1) (by exact_mod_cast hl0),
        Subtype.ext (by change (u : ℝ) = 1; linarith),
        Subtype.ext (by change (v : ℝ) = 0; linarith)⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · rfl
    · exact anglePiece_end _
    · exact (anglePiece_end _).symm

private def shiftTurns (x : ℝ) : ℝ := min (5*x) (6-5*x) - x

private noncomputable def shiftAngle (a : Angle) : ℝ := AddCircle.liftIco 1 0 shiftTurns a

private theorem continuous_shiftAngle : Continuous shiftAngle :=
  AddCircle.liftIco_zero_continuous (by norm_num [shiftTurns]) (by unfold shiftTurns; fun_prop)

private theorem shiftAngle_coe {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    shiftAngle (x : Angle) = shiftTurns x := by
  rcases lt_or_eq_of_le hx.2 with h | rfl
  · exact AddCircle.liftIco_zero_coe_apply ⟨hx.1, h⟩
  · rw [AddCircle.coe_period]
    change AddCircle.liftIco (1 : ℝ) 0 shiftTurns ((0 : ℝ) : Angle) = _
    rw [AddCircle.liftIco_zero_coe_apply (by constructor <;> norm_num : (0 : ℝ) ∈ Ico 0 1)]
    norm_num [shiftTurns]

noncomputable def attachAngle (a : Angle) : Angle := a + (shiftAngle a : Angle)

theorem continuous_attachAngle : Continuous attachAngle :=
  continuous_id.add ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_shiftAngle)

theorem attachAngle_coe (u : unitInterval) :
    attachAngle ((u : ℝ) : Angle) = ((turns u : ℝ) : Angle) := by
  rw [attachAngle, shiftAngle_coe u.property, ← AddCircle.coe_add]
  apply congrArg (fun t : ℝ ↦ (t : Angle))
  simp [shiftTurns, turns]

/-- The outer triangle edge traced by sector k. Negative passes use the same
counterclockwise outer edge with its parameter reversed. -/
def outerArc (k : Fin 15) : Fin 3 :=
  ⟨if k.val < 9 then k.val % 3 else 2 - k.val % 3, by split <;> omega⟩

def outerParam (k : Fin 15) (u : unitInterval) : unitInterval :=
  if k.val < 9 then u else unitInterval.symm u

theorem attachAngle_sectorLift (k : Fin 15) (u : unitInterval) :
    attachAngle (sectorAngle k u) =
      ((if k.val < 9 then ((k.val : ℝ) + u) / 3 else 6 - ((k.val : ℝ) + u) / 3 : ℝ) : Angle) := by
  let t : unitInterval := ⟨((k.val : ℝ) + (u : ℝ)) / 15, piece_lift_mem k u⟩
  change attachAngle ((t : ℝ) : Angle) = _
  rw [attachAngle_coe]
  apply congrArg (fun a : ℝ ↦ (a : Angle))
  change min (5 * (((k.val : ℝ) + u) / 15)) (6 - 5 * (((k.val : ℝ) + u) / 15)) = _
  split_ifs with h
  · have hk : (k.val : ℝ) + 1 ≤ 9 := by exact_mod_cast h
    rw [min_eq_left (by linarith [u.property.2])]
    ring
  · have hk : (9 : ℝ) ≤ k.val := by exact_mod_cast le_of_not_gt h
    rw [min_eq_right (by linarith [u.property.1])]
    ring

private theorem angle_eq_of_int_sub {x y : ℝ} (m : ℤ) (h : x - y = (m : ℝ)) :
    (x : Angle) = y := by
  apply sub_eq_zero.mp
  rw [← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  exact ⟨m, by simpa [zsmul_eq_mul] using h.symm⟩

/-- Angular compatibility of the five signed sides with the three target edges. -/
theorem attachAngle_sectorAngle (k : Fin 15) (u : unitInterval) :
    attachAngle (sectorAngle k u) = outerAngle (outerArc k) (outerParam k u) := by
  rw [attachAngle_sectorLift]
  apply angle_eq_of_int_sub (if k.val < 9 then (k.val / 3 : ℤ) else 5 - (k.val / 3 : ℤ))
  fin_cases k <;> norm_num [outerArc, outerParam, unitInterval.symm] <;> ring

/-- The starting and terminal target labels in the actual simplicial complex. -/
theorem outerArc_vertices : ∀ k : Fin 15,
    (outerVertex k.val).val =
      (if k.val < 9 then (outerArc k).val else (nextArc (outerArc k)).val) ∧
    (outerVertex (k.val + 1)).val =
      (if k.val < 9 then (nextArc (outerArc k)).val else (outerArc k).val) := by decide

/-- The attaching angle moves to the identity through continuous angular maps. -/
noncomputable def attachAngleHomotopy :
    ContinuousMap.Homotopy (⟨attachAngle, continuous_attachAngle⟩ : C(Angle, Angle))
      (ContinuousMap.id Angle) where
  toFun p := p.2 + (((1 - (p.1 : ℝ)) * shiftAngle p.2 : ℝ) : Angle)
  continuous_toFun := continuous_snd.add ((AddCircle.continuous_mk' (1 : ℝ)).comp
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_shiftAngle.comp continuous_snd)))
  map_zero_left := by intro a; simp [attachAngle]
  map_one_left := by intro a; simp

end MO409299.FiveEdge

end


section

namespace MO409299.FiveEdge

def atom (v : Vertex) : Ambient := Pi.single v 1

/-- Polar parametrization of a triangular sector and its subdivided outer collar.
The second input is the radius and the last input runs around the sector. -/
noncomputable def rawPolar (k : Fin 15) (r z : unitInterval) : Ambient :=
  let a := innerVertex k.val
  let b := innerVertex (k.val + 1)
  let c := outerVertex k.val
  let d := outerVertex (k.val + 1)
  let s := 2 * (r : ℝ) - 1
  if 2 * (r : ℝ) ≤ 1 then
    (1 - 2 * (r : ℝ)) • atom 18 + (2 * (r : ℝ) * (1 - (z : ℝ))) • atom a +
      (2 * (r : ℝ) * (z : ℝ)) • atom b
  else
    min (1 - s) (1 - (z : ℝ)) • atom a + max 0 ((z : ℝ) - s) • atom b +
      max 0 (s - (z : ℝ)) • atom c + min s (z : ℝ) • atom d

end MO409299.FiveEdge

end


section

namespace MO409299.FiveEdge

open Set

def facetIndex (k : Fin 15) (j : Fin 3) : Fin 45 := ⟨3*k.val+j.val, by omega⟩

theorem facet_inner : ∀ k : Fin 15, triangle (facetIndex k 0) =
    {18, innerVertex k, innerVertex (k.val + 1)} := by decide
theorem facet_middle : ∀ k : Fin 15, triangle (facetIndex k 1) =
    {innerVertex k, innerVertex (k.val + 1), outerVertex (k.val + 1)} := by decide
theorem facet_outer : ∀ k : Fin 15, triangle (facetIndex k 2) =
    {innerVertex k, outerVertex k, outerVertex (k.val + 1)} := by decide

noncomputable def triVec (A B C : Vertex) (a b c : ℝ) : Ambient :=
  a • atom A + b • atom B + c • atom C

private lemma atom_coord_nonneg (v j : Vertex) : 0 ≤ atom v j :=
  (single_mem_stdSimplex ℝ v).1 j

private lemma atom_coord_sum (v : Vertex) : ∑ j, atom v j = 1 :=
  (single_mem_stdSimplex ℝ v).2

theorem triVec_lies_on_facet {A B C : Vertex} (i : Fin 45) (hF : triangle i = {A,B,C})
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a+b+c = 1) :
    ∃ x : Space, inclusion x = triVec A B C a b c := by
  let f := triVec A B C a b c
  have hf : f ∈ stdSimplex ℝ Vertex := by
    refine ⟨fun j ↦ ?_, ?_⟩
    · exact add_nonneg (add_nonneg (mul_nonneg ha (atom_coord_nonneg A j))
        (mul_nonneg hb (atom_coord_nonneg B j))) (mul_nonneg hc (atom_coord_nonneg C j))
    · simp only [f, triVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, atom_coord_sum, mul_one, h]
  let p : stdSimplex ℝ Vertex := ⟨f, hf⟩
  refine ⟨⟨p, mem_iUnion.mpr ⟨i, mem_iInter.mpr fun j ↦ ?_⟩⟩, rfl⟩
  obtain ⟨j, hn⟩ := j
  rw [hF] at hn
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
  change a * atom A j + b * atom B j + c * atom C j = 0
  simp [atom, Pi.single_eq_of_ne hn.1, Pi.single_eq_of_ne hn.2.1, Pi.single_eq_of_ne hn.2.2]

theorem rawPolar_inner (k : Fin 15) (r z : unitInterval) (h : 2*(r:ℝ) ≤ 1) :
    rawPolar k r z = triVec 18 (innerVertex k) (innerVertex (k.val+1))
      (1-2*(r:ℝ)) (2*(r:ℝ)*(1-(z:ℝ))) (2*(r:ℝ)*(z:ℝ)) := by
  simp [rawPolar, triVec, h]

private theorem middle_seam (k : Fin 15) (r z : unitInterval) (hr : 2*(r:ℝ)=1) :
    (1-2*(r:ℝ)) • atom 18 + (2*(r:ℝ)*(1-(z:ℝ))) • atom (innerVertex k) +
      (2*(r:ℝ)*(z:ℝ)) • atom (innerVertex (k.val+1)) =
    min (1-(2*(r:ℝ)-1)) (1-(z:ℝ)) • atom (innerVertex k) +
      max 0 ((z:ℝ)-(2*(r:ℝ)-1)) • atom (innerVertex (k.val+1)) +
      max 0 ((2*(r:ℝ)-1)-(z:ℝ)) • atom (outerVertex k) +
      min (2*(r:ℝ)-1) (z:ℝ) • atom (outerVertex (k.val+1)) := by
  simp [hr, min_eq_right (show 1-(z:ℝ) ≤ 1 by linarith [z.property.1]),
    min_eq_left z.property.1, max_eq_right z.property.1, max_eq_left (neg_nonpos.mpr z.property.1)]

theorem rawPolar_collar (k : Fin 15) (r z : unitInterval) (h : 1 ≤ 2*(r:ℝ)) :
    rawPolar k r z =
    min (1-(2*(r:ℝ)-1)) (1-(z:ℝ)) • atom (innerVertex k) +
      max 0 ((z:ℝ)-(2*(r:ℝ)-1)) • atom (innerVertex (k.val+1)) +
      max 0 ((2*(r:ℝ)-1)-(z:ℝ)) • atom (outerVertex k) +
      min (2*(r:ℝ)-1) (z:ℝ) • atom (outerVertex (k.val+1)) := by
  unfold rawPolar
  dsimp
  split_ifs with hi
  · exact middle_seam k r z (le_antisymm hi h)
  · rfl

theorem rawPolar_middle (k : Fin 15) (r z : unitInterval) (h : 1 ≤ 2*(r:ℝ))
    (hz : 2*(r:ℝ)-1 ≤ (z:ℝ)) :
    rawPolar k r z = triVec (innerVertex k) (innerVertex (k.val+1)) (outerVertex (k.val+1))
      (1-(z:ℝ)) ((z:ℝ)-(2*(r:ℝ)-1)) (2*(r:ℝ)-1) := by
  rw [rawPolar_collar _ _ _ h]
  simp [triVec, min_eq_right (sub_le_sub_left hz 1), max_eq_right (sub_nonneg.mpr hz),
    max_eq_left (sub_nonpos.mpr hz), min_eq_left hz]

theorem rawPolar_outer (k : Fin 15) (r z : unitInterval) (h : 1 ≤ 2*(r:ℝ))
    (hz : (z:ℝ) ≤ 2*(r:ℝ)-1) :
    rawPolar k r z = triVec (innerVertex k) (outerVertex k) (outerVertex (k.val+1))
      (1-(2*(r:ℝ)-1)) ((2*(r:ℝ)-1)-(z:ℝ)) (z:ℝ) := by
  rw [rawPolar_collar _ _ _ h]
  simp [triVec, min_eq_left (sub_le_sub_left hz 1), max_eq_left (sub_nonpos.mpr hz),
    max_eq_right (sub_nonneg.mpr hz), min_eq_right hz]

theorem continuous_rawPolar (k : Fin 15) : Continuous (fun p : unitInterval × unitInterval ↦ rawPolar k p.1 p.2) := by
  unfold rawPolar
  apply continuous_if_le (by fun_prop) continuous_const
  · exact (by fun_prop : Continuous _).continuousOn
  · exact (by fun_prop : Continuous _).continuousOn
  · exact fun p he ↦ middle_seam k p.1 p.2 he

theorem rawPolar_mem (k : Fin 15) (r z : unitInterval) : ∃ x : Space, inclusion x = rawPolar k r z := by
  by_cases hr : 2*(r:ℝ) ≤ 1
  · rw [rawPolar_inner _ _ _ hr]
    apply triVec_lies_on_facet _ (facet_inner k) (sub_nonneg.mpr hr)
      (mul_nonneg (by linarith [r.property.1]) (sub_nonneg.mpr z.property.2))
      (mul_nonneg (by linarith [r.property.1]) z.property.1)
    ring
  · have h := le_of_not_ge hr
    rcases le_total (2*(r:ℝ)-1) (z:ℝ) with hz | hz
    · rw [rawPolar_middle _ _ _ h hz]
      apply triVec_lies_on_facet _ (facet_middle k) (sub_nonneg.mpr z.property.2)
        (sub_nonneg.mpr hz) (sub_nonneg.mpr h)
      ring
    · rw [rawPolar_outer _ _ _ h hz]
      apply triVec_lies_on_facet _ (facet_outer k) (by linarith [r.property.2])
        (sub_nonneg.mpr hz) z.property.1
      ring

noncomputable def polar (k : Fin 15) (r z : unitInterval) : Space := (rawPolar_mem k r z).choose

@[simp] theorem inclusion_polar (k : Fin 15) (r z : unitInterval) :
    inclusion (polar k r z) = rawPolar k r z := (rawPolar_mem k r z).choose_spec

theorem inclusion_injective : Function.Injective inclusion := fun _ _ h ↦ Subtype.ext (Subtype.ext h)

theorem continuous_polar (k : Fin 15) : Continuous (fun p : unitInterval × unitInterval ↦ polar k p.1 p.2) := by
  apply continuous_induced_rng.mpr
  apply continuous_induced_rng.mpr
  change Continuous (fun p : unitInterval × unitInterval ↦ inclusion (polar k p.1 p.2))
  simpa only [inclusion_polar] using continuous_rawPolar k

end MO409299.FiveEdge

end


section

namespace MO409299.FiveEdge.PolarFiber

abbrev S := Fin 15
abbrev I := unitInterval

def next (k : S) : S := k + 1
def inner (k : S) : Vertex := innerVertex k.val
def outer (k : S) : Vertex := outerVertex k.val

@[simp] theorem inner_succ (k : S) : innerVertex (k.val + 1) = inner (next k) :=
  (by decide : ∀ k : S, innerVertex (k.val + 1) = inner (next k)) k
@[simp] theorem outer_succ (k : S) : outerVertex (k.val + 1) = outer (next k) :=
  (by decide : ∀ k : S, outerVertex (k.val + 1) = outer (next k)) k
@[simp] theorem inner_inj (k l : S) : inner k = inner l ↔ k = l :=
  (by decide : ∀ k l : S, inner k = inner l ↔ k = l) k l
@[simp] theorem inner_ne_center (k : S) : inner k ≠ 18 :=
  (by decide : ∀ k : S, inner k ≠ 18) k
@[simp] theorem center_ne_inner (k : S) : (18 : Vertex) ≠ inner k := (inner_ne_center k).symm
@[simp] theorem outer_ne_center (k : S) : outer k ≠ 18 :=
  (by decide : ∀ k : S, outer k ≠ 18) k
@[simp] theorem center_ne_outer (k : S) : (18 : Vertex) ≠ outer k := (outer_ne_center k).symm
@[simp] theorem inner_ne_outer (k l : S) : inner k ≠ outer l :=
  (by decide : ∀ k l : S, inner k ≠ outer l) k l
@[simp] theorem outer_ne_inner (k l : S) : outer k ≠ inner l := (inner_ne_outer l k).symm
@[simp] theorem next_ne_self (k : S) : next k ≠ k :=
  (by decide : ∀ k : S, next k ≠ k) k
@[simp] theorem self_ne_next (k : S) : k ≠ next k := (next_ne_self k).symm
@[simp] theorem next_next_ne_self (k : S) : next (next k) ≠ k :=
  (by decide : ∀ k : S, next (next k) ≠ k) k
@[simp] theorem outer_ne_next (k : S) : outer k ≠ outer (next k) :=
  (by decide : ∀ k : S, outer k ≠ outer (next k)) k
@[simp] theorem next_ne_outer (k : S) : outer (next k) ≠ outer k := (outer_ne_next k).symm

structure Weights where
  center : ℝ
  innerStart : ℝ
  innerEnd : ℝ
  outerStart : ℝ
  outerEnd : ℝ

noncomputable def weights (r z : I) : Weights :=
  if 2 * (r : ℝ) ≤ 1 then
    ⟨1 - 2 * r, 2 * r * (1 - z), 2 * r * z, 0, 0⟩
  else
    let s := 2 * (r : ℝ) - 1
    ⟨0, min (1 - s) (1 - z), max 0 (z - s), max 0 (s - z), min s z⟩

/-- The center, two inner-ring coordinates and two boundary coordinates of a sector. -/
noncomputable def pack (k : S) (w : Weights) : Ambient :=
  Pi.single 18 w.center + Pi.single (inner k) w.innerStart + Pi.single (inner (next k)) w.innerEnd +
    Pi.single (outer k) w.outerStart + Pi.single (outer (next k)) w.outerEnd

@[simp] theorem pack_inner (k : S) (w : Weights) : pack k w (inner k) = w.innerStart := by
  simp [pack]
@[simp] theorem pack_inner_next (k : S) (w : Weights) : pack k w (inner (next k)) = w.innerEnd := by
  simp [pack]
@[simp] theorem pack_outer_next (k : S) (w : Weights) : pack k w (outer (next k)) = w.outerEnd := by
  simp [pack]

theorem pack_other_inner {k l : S} (w : Weights) (h₁ : l ≠ k) (h₂ : l ≠ next k) :
    pack k w (inner l) = 0 := by
  simp [pack, h₁, h₂]

/-- Linear radial height, doubled to give weights 0, 1 and 2 on the three rings. -/
def heightWeight (v : Vertex) : ℝ := if v.val < 3 then 2 else if v.val < 18 then 1 else 0

@[simp] theorem heightWeight_center : heightWeight 18 = 0 := by norm_num [heightWeight]
@[simp] theorem heightWeight_inner (k : S) : heightWeight (inner k) = 1 := by
  unfold heightWeight inner innerVertex
  simp only
  split_ifs <;> first | rfl | omega
@[simp] theorem heightWeight_outer (k : S) : heightWeight (outer k) = 2 := by
  unfold heightWeight outer outerVertex
  split_ifs <;> simp_all <;> omega

noncomputable def height (x : Ambient) : ℝ := ∑ v : Vertex, x v * heightWeight v

theorem height_add (x y : Ambient) : height (x + y) = height x + height y := by
  simp [height, add_mul, Finset.sum_add_distrib]
theorem height_single (v : Vertex) (a : ℝ) : height (Pi.single v a) = a * heightWeight v := by
  unfold height
  rw [Finset.sum_eq_single v]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

theorem height_pack (k : S) (w : Weights) :
    height (pack k w) = w.innerStart + w.innerEnd + 2 * (w.outerStart + w.outerEnd) := by
  simp only [pack, height_add, height_single, heightWeight_center, heightWeight_inner, heightWeight_outer]
  ring

noncomputable def vector (k : S) (r z : I) : Ambient := pack k (weights r z)

theorem height_vector (k : S) (r z : I) : height (vector k r z) = 2 * (r : ℝ) := by
  rw [vector, height_pack]
  unfold weights
  split
  · simp only; ring
  · dsimp only
    simp only [min_def, max_def]
    split_ifs <;> linarith

theorem start_pos {r z : I} (hr : (0 : ℝ) < r) (hr' : (r : ℝ) < 1) (hz : (z : ℝ) < 1) :
    0 < (weights r z).innerStart := by
  unfold weights
  split
  · dsimp only; positivity
  · dsimp only; exact lt_min (by linarith) (by linarith)

theorem angular_recovery (k : S) (r z : I) :
    vector k r z (inner (next k)) + vector k r z (outer (next k)) =
      if 2 * (r : ℝ) ≤ 1 then 2 * (r : ℝ) * (z : ℝ) else (z : ℝ) := by
  simp only [vector, pack_inner_next, pack_outer_next]
  unfold weights
  split
  · simp
  · dsimp only
    simp only [min_def, max_def]
    split_ifs <;> linarith

theorem radius_eq_of_vector_eq {k l : S} {r s z w : I} (h : vector k r z = vector l s w) :
    r = s := by
  have h' := congrArg height h
  rw [height_vector, height_vector] at h'
  exact Subtype.ext (by linarith)

theorem interior_injective {k l : S} {r z w : I} (hr : (0 : ℝ) < r)
    (hr' : (r : ℝ) < 1) (hz : (z : ℝ) < 1) (hw : (w : ℝ) < 1)
    (h : vector k r z = vector l r w) : k = l ∧ z = w := by
  have overlap {i j : S} {a b : I} (ha : (a : ℝ) < 1) (hij : vector i r a = vector j r b) :
      i = j ∨ i = next j := by
    by_contra! hn
    have hv := congrFun hij (inner i)
    have hp := start_pos hr hr' ha
    simp [vector, pack_other_inner _ hn.1 hn.2, ne_of_gt hp] at hv
  obtain hkl | hkl := overlap hz h
  · subst l
    refine ⟨rfl, Subtype.ext ?_⟩
    have a := angular_recovery k r z
    rw [h, angular_recovery] at a
    split at a
    · exact (mul_left_cancel₀ (by positivity : 2 * (r : ℝ) ≠ 0) a).symm
    · exact a.symm
  · rcases overlap hw h.symm with h' | h'
    · exact False.elim (self_ne_next l (h'.trans hkl))
    · exact False.elim (next_next_ne_self k (by rw [← h', ← hkl]))

private theorem smul_atom (a : ℝ) (v : Vertex) : a • atom v = Pi.single v a := by
  unfold atom
  rw [← Pi.single_smul', smul_eq_mul, mul_one]

theorem raw_eq_vector (k : S) (r z : I) : rawPolar k r z = vector k r z := by
  simp only [rawPolar, vector, weights, inner_succ, outer_succ]
  split <;> simp [pack, smul_atom, inner, outer]

/-- The two closed edges at a sector seam have the same barycentric point at every radius. -/
theorem vector_seam (k : S) (r : I) : vector k r 1 = vector (next k) r 0 := by
  unfold vector weights
  split
  · simp [pack]
  · rename_i hr
    have hs : 0 ≤ 2 * (r : ℝ) - 1 := by linarith
    have hs' : 2 * (r : ℝ) - 1 ≤ 1 := by linarith [r.property.2]
    have h' : 1 - (2 * (r : ℝ) - 1) ≤ 1 := by linarith
    simp [pack, hs, hs', h', sub_nonneg.mpr hs', sub_nonpos.mpr hs']
    linarith

/-- Choose the next closed edge at its left endpoint whenever a sector parameter equals one. -/
noncomputable def canonical (k : S) (z : I) : S × I :=
  if z = 1 then (next k, 0) else (k, z)

theorem canonical_lt_one (k : S) (z : I) : ((canonical k z).2 : ℝ) < 1 := by
  unfold canonical
  split
  · norm_num
  · rename_i hz
    exact lt_of_le_of_ne z.property.2 (fun h ↦ hz (Subtype.ext h))

theorem vector_canonical (k : S) (r z : I) :
    vector (canonical k z).1 r (canonical k z).2 = vector k r z := by
  by_cases hz : z = 1
  · subst z
    simpa [canonical] using (vector_seam k r).symm
  · simp [canonical, hz]

/-- A point away from both the center and the attached boundary determines its
sector and its parameter uniquely after the endpoint normalization. -/
theorem canonical_eq_of_vector_eq {k l : S} {r z w : I} (hr : (0 : ℝ) < r)
    (hr' : (r : ℝ) < 1) (h : vector k r z = vector l r w) : canonical k z = canonical l w := by
  rw [← vector_canonical k r z, ← vector_canonical l r w] at h
  obtain ⟨h₁, h₂⟩ := interior_injective hr hr' (canonical_lt_one k z) (canonical_lt_one l w) h
  exact Prod.ext h₁ h₂

theorem congr_of_canonical_eq {A : Type*} (a : S → I → A)
    (ha : ∀ k, a k 1 = a (next k) 0) {k l : S} {z w : I} (h : canonical k z = canonical l w) :
    a k z = a l w := by
  have rep (i : S) (u : I) : a (canonical i u).1 (canonical i u).2 = a i u := by
    by_cases hu : u = 1
    · subst u; simpa [canonical] using (ha i).symm
    · simp [canonical, hu]
  rw [← rep k z, h, rep]

/-- Radius is recovered by assigning doubled radial heights 0, 1 and 2 to the
center, the inner ring, and the attaching circle. -/
theorem raw_radius_eq {k l : S} {r s z w : I} (h : rawPolar k r z = rawPolar l s w) :
    r = s := by
  rw [raw_eq_vector, raw_eq_vector] at h
  exact radius_eq_of_vector_eq h

theorem raw_interior_eq {k l : S} {r z w : I} (hr : (0 : ℝ) < r)
    (hr' : (r : ℝ) < 1) (h : rawPolar k r z = rawPolar l r w) : canonical k z = canonical l w := by
  rw [raw_eq_vector, raw_eq_vector] at h
  exact canonical_eq_of_vector_eq hr hr' h

theorem raw_boundary (k : S) (z : I) : rawPolar k 1 z =
    (1 - (z : ℝ)) • atom (outerVertex k.val) + (z : ℝ) • atom (outerVertex (k.val + 1)) := by
  have hn := sub_nonneg.mpr z.property.2
  have hp := sub_nonpos.mpr z.property.2
  norm_num [rawPolar, min_eq_left hn, max_eq_left hp, max_eq_right hn, min_eq_right z.property.2]

theorem raw_center (k : S) (z : I) : rawPolar k 0 z = atom 18 := by
  norm_num [rawPolar]

/-- Complete elimination of coordinate equalities. On the attached boundary only the
image on the outer triangle remains; the positive intermediate radii have no folds. -/
theorem raw_fiber_cases {k l : S} {r s z w : I} (h : rawPolar k r z = rawPolar l s w) :
    r = s ∧ (r = 0 ∨ canonical k z = canonical l w ∨
      (r = 1 ∧ rawPolar k 1 z = rawPolar l 1 w)) := by
  have hrs := raw_radius_eq h
  subst s
  refine ⟨rfl, ?_⟩
  by_cases hr : r = 0
  · exact .inl hr
  by_cases hr' : r = 1
  · subst r; exact .inr (.inr ⟨rfl, h⟩)
  exact .inr (.inl (raw_interior_eq
    (lt_of_le_of_ne r.property.1 (fun a ↦ hr (Subtype.ext a.symm)))
    (lt_of_le_of_ne r.property.2 (fun a ↦ hr' (Subtype.ext a))) h))

/-- The only identifications of the polar parametrization are the collapsed center,
the seams of consecutive sectors, and equal values of the attaching map. -/
theorem raw_fiber_iff {k l : S} {r s z w : I} :
    rawPolar k r z = rawPolar l s w ↔
      r = s ∧ (r = 0 ∨ canonical k z = canonical l w ∨
        (r = 1 ∧
          (1 - (z : ℝ)) • atom (outerVertex k.val) + (z : ℝ) • atom (outerVertex (k.val + 1)) =
          (1 - (w : ℝ)) • atom (outerVertex l.val) + (w : ℝ) • atom (outerVertex (l.val + 1)))) := by
  constructor
  · intro h
    simpa only [raw_boundary] using raw_fiber_cases h
  · rintro ⟨rfl, h | h | ⟨h, hbound⟩⟩
    · subst r; simp only [raw_center]
    · rw [raw_eq_vector, raw_eq_vector, ← vector_canonical k r z, ← vector_canonical l r w, h]
    · subst r; simpa only [raw_boundary] using hbound

end MO409299.FiveEdge.PolarFiber

end


section

namespace MO409299.FiveEdge

open Topology

private theorem next_eq_nextArc : ∀ k : Fin 15, PolarFiber.next k = nextArc k := by decide

theorem polar_seam (k : Fin 15) (r : unitInterval) : polar k r 1 = polar (nextArc k) r 0 := by
  apply inclusion_injective
  rw [inclusion_polar, inclusion_polar, PolarFiber.raw_eq_vector, PolarFiber.raw_eq_vector,
    PolarFiber.vector_seam, next_eq_nextArc]

private theorem polar_factors_angle (r : unitInterval) {k l : Fin 15} {z w : unitInterval}
    (h : sectorAngle k z = sectorAngle l w) : polar k r z = polar l r w := by
  rcases anglePiece_eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · rfl
  · exact polar_seam _ _
  · exact (polar_seam _ _).symm

/-- The descended polar map uses one representative of each angle; its value is
independent of the chosen side of a sector seam. -/
noncomputable def radial (p : unitInterval × Angle) : Space :=
  let a := Function.surjInv sectorAngle_surjective p.2
  polar a.1 p.1 a.2

theorem radial_sector (k : Fin 15) (r z : unitInterval) :
    radial (r, sectorAngle k z) = polar k r z :=
  polar_factors_angle r (Function.surjInv_eq sectorAngle_surjective _)

theorem continuous_radial : Continuous radial := by
  let Q : Fin 15 × (unitInterval × unitInterval) → unitInterval × Angle :=
    fun p ↦ (p.2.1, sectorAngle p.1 p.2.2)
  have hQ : Continuous Q :=
    (continuous_fst.comp continuous_snd).prodMk (continuous_anglePiece.comp
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
  have hsurj : Function.Surjective Q := by
    rintro ⟨r, a⟩
    obtain ⟨⟨k,z⟩, hz⟩ := sectorAngle_surjective a
    exact ⟨⟨k,r,z⟩, Prod.ext rfl hz⟩
  have he : radial ∘ Q = fun p ↦ polar p.1 p.2.1 p.2.2 :=
    funext fun p ↦ radial_sector p.1 p.2.1 p.2.2
  apply (IsQuotientMap.of_surjective_continuous hsurj hQ).continuous_iff.mpr
  rw [he]
  exact continuous_prod_of_discrete_left.mpr continuous_polar

theorem radial_zero (a : Angle) : radial (0,a) = vertexPoint 18 := by
  obtain ⟨⟨k,z⟩, rfl⟩ := sectorAngle_surjective a
  change radial (0, sectorAngle k z) = _
  apply inclusion_injective
  rw [radial_sector, inclusion_polar, PolarFiber.raw_center]
  rfl

/-- Recover the cone radius and, away from the vertex and the glued rim, its angle. -/
theorem radial_fibers {r s : unitInterval} {a b : Angle}
    (h : radial (r,a) = radial (s,b)) :
    r = s ∧ (r = 0 ∨ a = b ∨ r = 1 ∧ radial (1,a) = radial (1,b)) := by
  obtain ⟨⟨k,z⟩, rfl⟩ := sectorAngle_surjective a
  obtain ⟨⟨l,w⟩, rfl⟩ := sectorAngle_surjective b
  change radial (_, sectorAngle k z) = radial (_, sectorAngle l w) at h
  rw [radial_sector, radial_sector] at h
  have hraw := congrArg inclusion h
  simp only [inclusion_polar] at hraw
  obtain ⟨hrs, h0 | hang | ⟨hone, hbd⟩⟩ := PolarFiber.raw_fiber_cases hraw
  · exact ⟨hrs, .inl h0⟩
  · exact ⟨hrs, .inr (.inl (PolarFiber.congr_of_canonical_eq sectorAngle
      (fun i ↦ (anglePiece_end i).trans (by rw [next_eq_nextArc])) hang))⟩
  · refine ⟨hrs, .inr (.inr ⟨hone, ?_⟩)⟩
    change radial (1, sectorAngle k z) = radial (1, sectorAngle l w)
    apply inclusion_injective
    rwa [radial_sector, radial_sector, inclusion_polar, inclusion_polar]

end MO409299.FiveEdge

end


section

namespace MO409299.FiveEdge

open Set

/-- Any point supported on a three-vertex facet is its barycentric sum. -/
private theorem facet_weights (x : Space) {i : Fin 45} {A B C : Vertex}
    (hF : triangle i = {A,B,C})
    (hs : ∀ v ∉ triangle i, inclusion x v = 0) :
    ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a+b+c=1 ∧ inclusion x = triVec A B C a b c := by
  have hcard : ({A,B,C} : Finset Vertex).card = 3 := hF ▸ triangle_card i
  have small (u v : Vertex) : ({u,v} : Finset Vertex).card ≠ 3 :=
    Nat.ne_of_lt (lt_of_le_of_lt Finset.card_le_two (by decide))
  have hAB : A ≠ B := by rintro rfl; exact small A C (by simpa using hcard)
  have hAC : A ≠ C := by rintro rfl; exact small B A (by simpa using hcard)
  have hBC : B ≠ C := by rintro rfl; exact small A B (by simpa using hcard)
  refine ⟨inclusion x A, inclusion x B, inclusion x C, x.val.property.1 A,
    x.val.property.1 B, x.val.property.1 C, ?_, ?_⟩
  · have hsum : ∑ j ∈ triangle i, inclusion x j = 1 := by
      calc
        _ = ∑ j, inclusion x j := Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => hs j hj)
        _ = 1 := x.val.property.2
    simpa [hF, hAB, hAC, hBC, add_assoc] using hsum
  · funext j
    by_cases hjA : j = A
    · subst j
      simp [triVec, atom, hAB, hAC]
    by_cases hjB : j = B
    · subst j
      simp [triVec, atom, Ne.symm hAB, hBC]
    by_cases hjC : j = C
    · subst j
      simp [triVec, atom, Ne.symm hAC, Ne.symm hBC]
    have hx := hs j (by simp [hF, hjA, hjB, hjC])
    simp [triVec, atom, hjA, hjB, hjC, hx]

private theorem covers_inner (k : Fin 15) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (ht : a+b+c=1) :
    ∃ r z : unitInterval, rawPolar k r z =
      triVec 18 (innerVertex k) (innerVertex (k.val+1)) a b c := by
  let r : unitInterval := ⟨(b+c)/2, by constructor <;> linarith⟩
  let z : unitInterval := ⟨c/(b+c), div_nonneg hc (add_nonneg hb hc),
    div_le_one_of_le₀ (by linarith) (add_nonneg hb hc)⟩
  have hprod : (b+c)*(z:ℝ) = c := by
    change (b+c)*(c/(b+c)) = c
    by_cases hzero : b+c = 0
    · rw [hzero, zero_mul]
      linarith
    · field_simp
  have hr : 2*(r:ℝ) = b+c := by dsimp [r]; ring
  refine ⟨r, z, ?_⟩
  rw [rawPolar_inner k r z (by linarith), hr, hprod]
  congr 1 <;> nlinarith

private theorem covers_middle (k : Fin 15) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (ht : a+b+c=1) :
    ∃ r z : unitInterval, rawPolar k r z =
      triVec (innerVertex k) (innerVertex (k.val+1)) (outerVertex (k.val+1)) a b c := by
  let r : unitInterval := ⟨(1+c)/2, by constructor <;> linarith⟩
  let z : unitInterval := ⟨b+c, by constructor <;> linarith⟩
  have hr : 2*(r:ℝ) = 1+c := by dsimp [r]; ring
  have hz : (z:ℝ) = b+c := rfl
  refine ⟨r, z, ?_⟩
  rw [rawPolar_middle k r z (by linarith) (by linarith), hr, hz]
  congr 1 <;> linarith

private theorem covers_outer (k : Fin 15) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (ht : a+b+c=1) :
    ∃ r z : unitInterval, rawPolar k r z =
      triVec (innerVertex k) (outerVertex k) (outerVertex (k.val+1)) a b c := by
  let r : unitInterval := ⟨(1+b+c)/2, by constructor <;> linarith⟩
  let z : unitInterval := ⟨c, by constructor <;> linarith⟩
  have hr : 2*(r:ℝ) = 1+b+c := by dsimp [r]; ring
  have hz : (z:ℝ) = c := rfl
  refine ⟨r, z, ?_⟩
  rw [rawPolar_outer k r z (by linarith) (by linarith), hr, hz]
  congr 1 <;> linarith

theorem polar_surjective (x : Space) : ∃ k r z, polar k r z = x := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp x.property
  have hs (v : Vertex) (hv : v ∉ triangle i) : inclusion x v = 0 := mem_iInter.mp hi ⟨v,hv⟩
  have hf : ∀ j : Fin 45, ∃ k : Fin 15,
      j = facetIndex k 0 ∨ j = facetIndex k 1 ∨ j = facetIndex k 2 := by decide
  obtain ⟨k, hi | hi | hi⟩ := hf i
  · obtain ⟨a,b,c,ha,hb,hc,ht,he⟩ := facet_weights x (hi ▸ facet_inner k) hs
    obtain ⟨r,z,hrz⟩ := covers_inner k ha hb hc ht
    exact ⟨k,r,z,inclusion_injective ((inclusion_polar k r z).trans (hrz.trans he.symm))⟩
  · obtain ⟨a,b,c,ha,hb,hc,ht,he⟩ := facet_weights x (hi ▸ facet_middle k) hs
    obtain ⟨r,z,hrz⟩ := covers_middle k ha hb hc ht
    exact ⟨k,r,z,inclusion_injective ((inclusion_polar k r z).trans (hrz.trans he.symm))⟩
  · obtain ⟨a,b,c,ha,hb,hc,ht,he⟩ := facet_weights x (hi ▸ facet_outer k) hs
    obtain ⟨r,z,hrz⟩ := covers_outer k ha hb hc ht
    exact ⟨k,r,z,inclusion_injective ((inclusion_polar k r z).trans (hrz.trans he.symm))⟩

end MO409299.FiveEdge

end


section

namespace MO409299.FiveEdge

open Set Topology

private def outerLabel (a : Fin 3) : Vertex := ⟨a.val, by omega⟩

private theorem outerLabel_inj {a b : Fin 3} : outerLabel a = outerLabel b ↔ a = b :=
  ⟨fun h ↦ Fin.ext (congrArg (fun v : Vertex ↦ v.val) h), congrArg _⟩

private def firstSector (a : Fin 3) : Fin 15 := ⟨a.val, by omega⟩

private noncomputable def boundaryPiece (a : Fin 3) (u : unitInterval) : Space :=
  polar (firstSector a) 1 u

private theorem continuous_boundaryPiece :
    Continuous fun p : Fin 3 × unitInterval ↦ boundaryPiece p.1 p.2 :=
  continuous_prod_of_discrete_left.mpr fun a ↦
    (continuous_polar (firstSector a)).comp (continuous_const.prodMk continuous_id)

private theorem polar_one_coords (k : Fin 15) (z : unitInterval) :
    inclusion (polar k 1 z) =
      (1 - (z : ℝ)) • atom (outerVertex k.val) + (z : ℝ) • atom (outerVertex (k.val + 1)) := by
  rw [inclusion_polar, rawPolar_outer k 1 z (by norm_num) (by norm_num; exact z.property.2)]
  norm_num [triVec]

private theorem firstSector_labels : ∀ a : Fin 3,
    outerVertex (firstSector a).val = outerLabel a ∧
    outerVertex ((firstSector a).val + 1) = outerLabel (nextArc a) := by decide

private theorem boundaryPiece_coords (a : Fin 3) (z : unitInterval) :
    inclusion (boundaryPiece a z) =
      (1 - (z : ℝ)) • atom (outerLabel a) + (z : ℝ) • atom (outerLabel (nextArc a)) := by
  rw [boundaryPiece, polar_one_coords, (firstSector_labels a).1, (firstSector_labels a).2]

private theorem boundaryPiece_coord (a : Fin 3) (z : unitInterval) (j : Fin 3) :
    inclusion (boundaryPiece a z) (outerLabel j) =
      (if j = a then 1 - (z : ℝ) else 0) + (if j = nextArc a then (z : ℝ) else 0) := by
  rw [boundaryPiece_coords]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, atom, Pi.single_apply, outerLabel_inj]
  split_ifs <;> simp_all

private theorem boundaryPiece_end (a : Fin 3) : boundaryPiece a 1 = boundaryPiece (nextArc a) 0 := by
  apply inclusion_injective
  simp [boundaryPiece_coords]

private theorem boundaryPiece_congr {a b : Fin 3} {z w : unitInterval}
    (h : outerAngle a z = outerAngle b w) : boundaryPiece a z = boundaryPiece b w := by
  obtain ⟨rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ := anglePiece_eq_iff.mp h
  · rfl
  · exact boundaryPiece_end _
  · exact (boundaryPiece_end _).symm

private theorem boundaryPiece_reflect {a b : Fin 3} {z w : unitInterval}
    (h : boundaryPiece a z = boundaryPiece b w) : outerAngle a z = outerAngle b w := by
  have read (j : Fin 3) :
      (if j = a then 1 - (z : ℝ) else 0) + (if j = nextArc a then (z : ℝ) else 0) =
      (if j = b then 1 - (w : ℝ) else 0) + (if j = nextArc b then (w : ℝ) else 0) := by
    simpa only [boundaryPiece_coord] using congrArg (fun x ↦ inclusion x (outerLabel j)) h
  have distinct : ∀ i : Fin 3, nextArc i ≠ i ∧ nextArc (nextArc i) ≠ i := by decide
  have cases3 : ∀ i j : Fin 3, i = j ∨ nextArc i = j ∨ nextArc j = i := by decide
  rw [anglePiece_eq_iff]
  obtain rfl | rfl | rfl := cases3 a b
  · have he := read (nextArc a)
    simp [(distinct a).1] at he
    exact Or.inl ⟨rfl, Subtype.ext he⟩
  · have hz := read a
    have hw := read (nextArc (nextArc a))
    simp [(distinct a).1.symm, (distinct a).2.symm] at hz
    simp [(distinct a).2, (distinct (nextArc a)).1] at hw
    exact Or.inr (Or.inl ⟨rfl, Subtype.ext (by change (z : ℝ) = 1; linarith),
      Subtype.ext (by change (w : ℝ) = 0; linarith)⟩)
  · have hw := read b
    have hz := read (nextArc (nextArc b))
    simp [(distinct b).1.symm, (distinct b).2.symm] at hw
    simp [(distinct b).2, (distinct (nextArc b)).1] at hz
    exact Or.inr (Or.inr ⟨rfl, hz,
      Subtype.ext (by change (w : ℝ) = 1; linarith)⟩)

private noncomputable def outerRep : Angle → Fin 3 × unitInterval :=
  Function.surjInv (@anglePiece_surjective 3 _)

private theorem outerRep_spec (x : Angle) :
    outerAngle (outerRep x).1 (outerRep x).2 = x :=
  Function.surjInv_eq (@anglePiece_surjective 3 _) x

/-- The three-edge circle embedded as the boundary subcomplex of the realization. -/
noncomputable def angleBoundary (x : Angle) : Space :=
  boundaryPiece (outerRep x).1 (outerRep x).2

private theorem angleBoundary_piece (a : Fin 3) (z : unitInterval) :
    angleBoundary (outerAngle a z) = boundaryPiece a z :=
  boundaryPiece_congr (outerRep_spec _)

theorem continuous_angleBoundary : Continuous angleBoundary := by
  apply (@anglePiece_isQuotientMap 3 _).continuous_iff.mpr
  simpa only [Function.comp_def, angleBoundary_piece] using continuous_boundaryPiece

theorem angleBoundary_injective : Function.Injective angleBoundary := by
  intro x y h
  exact (outerRep_spec x).symm.trans ((boundaryPiece_reflect h).trans (outerRep_spec y))

/-- The polar map on its outside rim realizes exactly the specified attaching map. -/
theorem polar_one_eq (k : Fin 15) (z : unitInterval) :
    polar k 1 z = angleBoundary (attachAngle (sectorAngle k z)) := by
  rw [attachAngle_sectorAngle, angleBoundary_piece]
  apply inclusion_injective
  rw [polar_one_coords, boundaryPiece_coords]
  obtain ⟨h0, h1⟩ := outerArc_vertices k
  by_cases hk : k.val < 9
  · simp only [hk, if_true] at h0 h1
    have h0' : outerVertex k.val = outerLabel (outerArc k) := Fin.ext h0
    have h1' : outerVertex (k.val+1) = outerLabel (nextArc (outerArc k)) := Fin.ext h1
    rw [h0', h1']
    simp only [outerParam, if_pos hk]
  · simp only [hk, if_false] at h0 h1
    have h0' : outerVertex k.val = outerLabel (nextArc (outerArc k)) := Fin.ext h0
    have h1' : outerVertex (k.val+1) = outerLabel (outerArc k) := Fin.ext h1
    rw [h0', h1']
    simp only [outerParam, if_neg hk, unitInterval.coe_symm_eq, sub_sub_cancel]
    exact add_comm _ _

end MO409299.FiveEdge

end


section

namespace MO409299

open Set Topology

/-- Radial presentation of a disk attached to a boundary space by an attaching
map homotopic to the identity. The directions may be any compact space. -/
structure ConePresentation (S X : Type*) [TopologicalSpace S] [TopologicalSpace X] where
  center : X
  q : unitInterval × S → X
  continuous_q : Continuous q
  surjective_q : Function.Surjective q
  a : S → S
  b : S → X
  continuous_b : Continuous b
  H : unitInterval × S → S
  continuous_H : Continuous H
  H_zero : ∀ z, H (0, z) = a z
  H_one : ∀ z, H (1, z) = z
  q_zero : ∀ z, q (0, z) = center
  q_one : ∀ z, q (1, z) = b (a z)
  fibers : ∀ r s z w, q (r, z) = q (s, w) →
    r = s ∧ (r = 0 ∨ z = w ∨ (r = 1 ∧ a z = a w))

namespace ConePresentation

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] (C : ConePresentation S X)

private noncomputable def clip : ℝ → unitInterval := projIcc 0 1 zero_le_one

private theorem continuous_clip : Continuous clip := continuous_projIcc

private theorem clip_of_ge {r : ℝ} (hr : 1 ≤ r) : clip r = 1 := projIcc_of_right_le _ hr

@[simp] private theorem clip_zero : clip 0 = 0 := projIcc_of_le_left _ le_rfl
@[simp] private theorem clip_one : clip 1 = 1 := clip_of_ge le_rfl
@[simp] private theorem clip_coe (r : unitInterval) : clip (r : ℝ) = r := projIcc_of_mem _ r.property

/-- Extend the radial quotient map across an outer collar. At radius two,
the attaching homotopy has changed the boundary value into the boundary parametrization. -/
private noncomputable def extendRadius (p : ℝ × S) : X :=
  if p.1 ≤ 1 then C.q (clip p.1, p.2) else C.b (C.H (clip (p.1 - 1), p.2))

private theorem continuous_extendRadius : Continuous C.extendRadius := by
  apply Continuous.if_le
  · exact C.continuous_q.comp ((continuous_clip.comp continuous_fst).prodMk continuous_snd)
  · exact C.continuous_b.comp (C.continuous_H.comp
      ((continuous_clip.comp (continuous_fst.sub continuous_const)).prodMk continuous_snd))
  · exact continuous_fst
  · exact continuous_const
  · intro p hp
    simp [hp, C.q_one, C.H_zero]

private theorem extend_outer {r : ℝ} (hr : 1 ≤ r) (z : S) :
    C.extendRadius (r, z) = C.b (C.H (clip (r - 1), z)) := by
  rcases hr.eq_or_lt with rfl | h
  · simp [extendRadius, C.H_zero, C.q_one]
  · simp [extendRadius, h.not_ge]

@[simp] private theorem extend_two (z : S) : C.extendRadius (2, z) = C.b z := by
  rw [C.extend_outer (by norm_num)]
  norm_num [C.H_one]

@[simp] private theorem extend_disk (r : unitInterval) (z : S) :
    C.extendRadius ((r : ℝ), z) = C.q (r, z) := by simp [extendRadius, r.2.2]

@[simp] private theorem extend_zero (z : S) : C.extendRadius (0, z) = C.center := by
  simpa using (C.extend_disk 0 z).trans (C.q_zero z)

@[simp] private theorem extend_one (z : S) : C.extendRadius (1, z) = C.b (C.a z) := by
  simpa using (C.extend_disk 1 z).trans (C.q_one z)

/-- Push the inner disk outward. The extended radius rises to two and then
returns to one, tracing the attaching homotopy in both directions. -/
private noncomputable def first (p : unitInterval × (unitInterval × S)) : X :=
  C.extendRadius (min ((1 + 3 * (p.1 : ℝ)) * (p.2.1 : ℝ))
    (1 + 2 * (p.1 : ℝ) * (1 - (p.2.1 : ℝ))), p.2.2)

private theorem continuous_first : Continuous C.first := by
  unfold first
  apply C.continuous_extendRadius.comp
  fun_prop

private theorem first_start (u : unitInterval × S) : C.first (0, u) = C.q u := by
  rcases u with ⟨r,z⟩
  simp [first, min_eq_left r.2.2]

private theorem first_center (t : unitInterval) (z : S) : C.first (t, 0, z) = C.center := by
  have h : (0 : ℝ) ≤ 1 + 2 * (t : ℝ) := by linarith [t.2.1]
  simp [first, min_eq_left h]

private theorem first_rim (t : unitInterval) (z : S) : C.first (t, 1, z) = C.b (C.a z) := by
  have h : (1 : ℝ) ≤ 1 + 3 * (t : ℝ) := by linarith [t.2.1]
  simp [first, min_eq_right h]

/-- Shrink the recoded disk radially through the extended quotient map. -/
private noncomputable def second (p : unitInterval × (unitInterval × S)) : X :=
  C.extendRadius ((1 - (p.1 : ℝ)) * min (4 * (p.2.1 : ℝ)) 2,
    C.H (clip (2 - 2 * (p.2.1 : ℝ)), p.2.2))

private theorem continuous_second : Continuous C.second := by
  unfold second
  apply C.continuous_extendRadius.comp
  apply Continuous.prodMk
  · fun_prop
  · apply C.continuous_H.comp
    exact (continuous_clip.comp (by fun_prop)).prodMk (continuous_snd.comp continuous_snd)

private theorem second_center (t : unitInterval) (z : S) : C.second (t, 0, z) = C.center := by
  simp [second]

private theorem second_rim (t : unitInterval) (z : S) :
    C.second (t, 1, z) = C.extendRadius ((1 - (t : ℝ)) * 2, C.a z) := by
  norm_num [second, C.H_zero]

private theorem second_end (u : unitInterval × S) : C.second (1, u) = C.center := by
  simp [second]

private theorem join_stages (u : unitInterval × S) : C.first (1, u) = C.second (0, u) := by
  rcases u with ⟨r,z⟩
  change C.extendRadius (min ((1 + 3 * (1 : ℝ)) * (r : ℝ))
    (1 + 2 * (1 : ℝ) * (1 - (r : ℝ))), z) =
    C.extendRadius ((1 - (0 : ℝ)) * min (4 * (r : ℝ)) 2, C.H (clip (2 - 2 * (r : ℝ)), z))
  norm_num only [mul_one, sub_zero, one_mul]
  by_cases h : (r : ℝ) ≤ 1 / 2
  · rw [min_eq_left (by linarith : 4 * (r : ℝ) ≤ 1 + 2 * (1 - r)),
      min_eq_left (by linarith : 4 * (r : ℝ) ≤ 2), clip_of_ge (by linarith), C.H_one]
  · rw [min_eq_right (by linarith : 1 + 2 * (1 - (r : ℝ)) ≤ 4 * r),
      min_eq_right (by linarith : (2 : ℝ) ≤ 4 * r), C.extend_two,
      C.extend_outer (by linarith [r.2.2])]
    ring_nf

private def Respects (F : unitInterval × (unitInterval × S) → X) : Prop :=
  ∀ t u v, C.q u = C.q v → F (t,u) = F (t,v)

private theorem respects_of_ends (F : unitInterval × (unitInterval × S) → X)
    (hzero : ∀ t z, F (t,0,z) = C.center)
    (hone : ∀ t z w, C.a z = C.a w → F (t,1,z) = F (t,1,w)) : C.Respects F := by
  rintro t ⟨r,z⟩ ⟨s,w⟩ he
  obtain ⟨rfl, h | h | ⟨h, ha⟩⟩ := C.fibers r s z w he
  · subst r
    rw [hzero, hzero]
  · subst w
    rfl
  · subst r
    exact hone _ _ _ ha

private theorem first_respects : C.Respects C.first :=
  C.respects_of_ends _ C.first_center (by intro t z w h; rw [C.first_rim, C.first_rim, h])

private theorem second_respects : C.Respects C.second :=
  C.respects_of_ends _ C.second_center (by intro t z w h; rw [C.second_rim, C.second_rim, h])

private noncomputable def descend (F : unitInterval × (unitInterval × S) → X)
    (p : unitInterval × X) := F (p.1, Function.surjInv C.surjective_q p.2)

private theorem descend_q {F : unitInterval × (unitInterval × S) → X} (hF : C.Respects F)
    (t : unitInterval) (u : unitInterval × S) : C.descend F (t, C.q u) = F (t,u) :=
  hF _ _ _ (Function.surjInv_eq C.surjective_q _)

variable [CompactSpace S] [T2Space X]

private theorem continuous_descend {F : unitInterval × (unitInterval × S) → X}
    (hf : Continuous F) (hF : C.Respects F) : Continuous (C.descend F) := by
  let Q : unitInterval × (unitInterval × S) → unitInterval × X := fun p ↦ (p.1, C.q p.2)
  have hc : Continuous Q := continuous_fst.prodMk (C.continuous_q.comp continuous_snd)
  have hs : Function.Surjective Q := by
    rintro ⟨t,x⟩
    obtain ⟨u,rfl⟩ := C.surjective_q x
    exact ⟨(t,u), rfl⟩
  apply (hc.isClosedMap.isQuotientMap hc hs).continuous_iff.mpr
  have he : C.descend F ∘ Q = F := by
    funext p
    exact C.descend_q hF p.1 p.2
  rwa [he]

/-- The presented mapping cone has an explicit continuous contraction from
the constant at its cone vertex to the identity. -/
theorem contraction : ∃ F : unitInterval × X → X, Continuous F ∧
    (∀ x, F (0,x) = C.center) ∧ (∀ x, F (1,x) = x) := by
  let A := C.descend C.first
  let B := C.descend C.second
  have ha : Continuous A := C.continuous_descend C.continuous_first C.first_respects
  have hb : Continuous B := C.continuous_descend C.continuous_second C.second_respects
  let mid : C(X,X) := ⟨fun x ↦ A (1,x), ha.comp (continuous_const.prodMk continuous_id)⟩
  let H₁ : (ContinuousMap.id X).Homotopy mid :=
    { toFun := A, continuous_toFun := ha,
      map_zero_left := fun x ↦ by
        obtain ⟨u,rfl⟩ := C.surjective_q x
        exact (C.descend_q C.first_respects 0 u).trans (C.first_start u)
      map_one_left := fun _ ↦ rfl }
  let H₂ : mid.Homotopy (ContinuousMap.const X C.center) :=
    { toFun := B, continuous_toFun := hb,
      map_zero_left := fun x ↦ by
        obtain ⟨u,rfl⟩ := C.surjective_q x
        exact (C.descend_q C.second_respects 0 u).trans
          ((C.join_stages u).symm.trans (C.descend_q C.first_respects 1 u).symm)
      map_one_left := fun x ↦ by
        obtain ⟨u,rfl⟩ := C.surjective_q x
        exact (C.descend_q C.second_respects 1 u).trans (C.second_end u) }
  let G := (H₁.trans H₂).symm
  exact ⟨G, G.continuous, G.map_zero_left, G.map_one_left⟩

end ConePresentation
end MO409299

end


section

namespace MO409299

/-- Collapse the zero-radius circle to one point and identify unit-radius
directions with the same attaching value. Other radial points stay distinct. -/
def radialSetoid {S : Type*} (a : S → S) : Setoid (unitInterval × S) where
  r p q := p.1 = q.1 ∧ (p.1 = 0 ∨ p.2 = q.2 ∨ (p.1 = 1 ∧ a p.2 = a q.2))
  iseqv := by
    constructor
    · exact fun p ↦ ⟨rfl, .inr (.inl rfl)⟩
    · rintro ⟨r,z⟩ ⟨_,w⟩ ⟨rfl, h | h | ⟨h,k⟩⟩
      · exact ⟨rfl, .inl h⟩
      · exact ⟨rfl, .inr (.inl h.symm)⟩
      · exact ⟨rfl, .inr (.inr ⟨h,k.symm⟩)⟩
    · rintro ⟨r,z⟩ ⟨_,w⟩ ⟨_,v⟩ ⟨rfl,h⟩ ⟨rfl,k⟩
      rcases h with h | h | ⟨h,ha⟩
      · exact ⟨rfl, .inl h⟩
      · exact ⟨rfl, h ▸ k⟩
      · rcases k with k | k | ⟨_,ka⟩
        · exact ⟨rfl, .inl k⟩
        · exact ⟨rfl, .inr (.inr ⟨h, k ▸ ha⟩)⟩
        · exact ⟨rfl, .inr (.inr ⟨h, ha.trans ka⟩)⟩

namespace ConePresentation

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] (C : ConePresentation S X)

theorem radialSetoid_iff (u v : unitInterval × S) :
    (radialSetoid C.a).r u v ↔ C.q u = C.q v := by
  rcases u with ⟨r,z⟩
  rcases v with ⟨s,w⟩
  constructor
  · rintro ⟨rfl, rfl | rfl | ⟨rfl,h⟩⟩
    · rw [C.q_zero, C.q_zero]
    · rfl
    · rw [C.q_one, C.q_one, h]
  · exact C.fibers r s z w

/-- The homeomorphism sends each equivalence class to the value of the
presentation map on any representative. -/
noncomputable def quotientHomeomorph [CompactSpace S] [T2Space X] :
    Quotient (radialSetoid C.a) ≃ₜ X := by
  let f : Quotient (radialSetoid C.a) → X :=
    Quotient.lift C.q (fun u v h ↦ (C.radialSetoid_iff u v).mp h)
  have hf : Function.Bijective f := by
    constructor
    · intro x y
      induction x using Quotient.inductionOn with
      | _ u =>
        induction y using Quotient.inductionOn with
        | _ v => exact fun h ↦ Quotient.sound ((C.radialSetoid_iff u v).mpr h)
    · intro x
      obtain ⟨u,rfl⟩ := C.surjective_q x
      exact ⟨Quotient.mk _ u,rfl⟩
  let e := Equiv.ofBijective f hf
  have he : Continuous e := C.continuous_q.quotient_lift _
  exact he.homeoOfEquivCompactToT2

@[simp] theorem quotientHomeomorph_mk [CompactSpace S] [T2Space X] (u : unitInterval × S) :
    C.quotientHomeomorph (Quotient.mk _ u) = C.q u := rfl

end ConePresentation
end MO409299

end


section

namespace MO409299.FiveEdge

open OMA.S_mo_409299

theorem radial_surjective : Function.Surjective radial := by
  intro x
  obtain ⟨k,r,z,hx⟩ := polar_surjective x
  exact ⟨(r,sectorAngle k z), (radial_sector k r z).trans hx⟩

theorem radial_one (z : Angle) : radial (1,z) = angleBoundary (attachAngle z) := by
  obtain ⟨⟨k,u⟩,rfl⟩ := sectorAngle_surjective z
  change radial (1, sectorAngle k u) = _
  rw [radial_sector, polar_one_eq]

/-- The concrete barycentric complex is the cone on the +++-- circle attachment. -/
noncomputable def conePresentation : MO409299.ConePresentation Angle Space where
  center := vertexPoint 18
  q := radial
  continuous_q := continuous_radial
  surjective_q := radial_surjective
  a := attachAngle
  b := angleBoundary
  continuous_b := continuous_angleBoundary
  H := attachAngleHomotopy
  continuous_H := attachAngleHomotopy.continuous
  H_zero := attachAngleHomotopy.apply_zero
  H_one := attachAngleHomotopy.apply_one
  q_zero := radial_zero
  q_one := radial_one
  fibers := by
    intro r s z w h
    obtain ⟨he, h0 | hz | ⟨h1,hb⟩⟩ := radial_fibers h
    · exact ⟨he, .inl h0⟩
    · exact ⟨he, .inr (.inl hz)⟩
    · rw [radial_one, radial_one] at hb
      exact ⟨he, .inr (.inr ⟨h1, angleBoundary_injective hb⟩)⟩

/-- The only quotient identifications collapse the center and glue the rim by
the explicit attaching map; intermediate radii retain their original angles. -/
noncomputable def quotientHomeomorph :
    Quotient (MO409299.radialSetoid attachAngle) ≃ₜ Space :=
  conePresentation.quotientHomeomorph

/-- A joint contraction of the 19-vertex, 45-facet realization itself. -/
theorem contraction : ∃ F : unitInterval × Space → Space, Continuous F ∧
    (∀ x, F (0,x) = vertexPoint 18) ∧ (∀ x, F (1,x) = x) :=
  conePresentation.contraction

theorem contractibleSpace : ContractibleSpace Space := by
  obtain ⟨F,hF,h0,h1⟩ := contraction
  let K : (ContinuousMap.const Space (vertexPoint 18)).Homotopy (ContinuousMap.id Space) :=
    { toFun := F, continuous_toFun := hF, map_zero_left := h0, map_one_left := h1 }
  exact (contractible_iff_id_nullhomotopic Space).mpr ⟨vertexPoint 18, ⟨K.symm⟩⟩

theorem metricAR : IsMetricAR Space := by
  obtain ⟨F,hF,h0,h1⟩ := contraction
  exact metricAR_of_contraction (vertexPoint 18) F hF h0 h1

end MO409299.FiveEdge

end


section

namespace MO409299.FiveEdge

open Set Topology OMA.S_mo_409299

universe u v

/-- Transport an explicit contraction and neighborhood retractions to a
homeomorphic space. The ambient metric spaces have the universe of the target
space, independently of the universe of the source. -/
private theorem transportAR {A : Type v} {B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₜ B)
    (hANR : ∀ (Y : Type u) [MetricSpace Y] (f : A → Y), IsClosedEmbedding f →
      ∃ U : Set Y, IsOpen U ∧ ∃ hin : ∀ x, f x ∈ U,
        ∃ r : U → A, Continuous r ∧ ∀ x, r ⟨f x, hin x⟩ = x)
    (p : A) (H : unitInterval × A → A) (hH : Continuous H)
    (h0 : ∀ x, H (0,x) = p) (h1 : ∀ x, H (1,x) = x) : IsMetricAR B := by
  apply MO409299.metricAR_of_ANR_contraction (p := e p)
    (H := fun z ↦ e (H (z.1,e.symm z.2)))
  · intro Y _ f hf
    obtain ⟨U, hopen, hin, r, hr, hfix⟩ := hANR Y (f ∘ e) (hf.comp e.isClosedEmbedding)
    have hin' (y : B) : f y ∈ U := by simpa using hin (e.symm y)
    refine ⟨U, hopen, hin', e ∘ r, e.continuous.comp hr, ?_⟩
    intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    exact congrArg e (hfix x)
  · exact e.continuous.comp (hH.comp (continuous_fst.prodMk
      (e.symm.continuous.comp continuous_snd)))
  · intro x
    rw [h0]
  · intro x
    rw [h1, e.apply_symm_apply]

/-- The concrete finite polyhedron is an absolute retract against metric
ambient spaces in every universe. -/
theorem ulift_metricAR : IsMetricAR (ULift.{u} Space) := by
  obtain ⟨H,hH,h0,h1⟩ := contraction
  exact transportAR Homeomorph.ulift.symm metricANR (vertexPoint 18) H hH h0 h1

/-- The lifted polyhedron has a basis of open absolute retracts for the same
universe of metric ambient spaces. -/
theorem ulift_locallyMetricAR : IsLocallyMetricAR (ULift.{u} Space) := by
  let e : Space ≃ₜ ULift.{u} Space := Homeomorph.ulift.symm
  intro p U hU hp
  have hp' : e.symm p ∈ e ⁻¹' U := by simpa using hp
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp (hU.preimage e.continuous) (e.symm p) hp'
  let V := starBall (e.symm p) r
  have hV : IsOpen V := isOpen_starBall _ _
  have hVU : V ⊆ e ⁻¹' U := inter_subset_right.trans hball
  obtain ⟨H,hH,h0,h1⟩ := starBall_contraction (e.symm p) hr
  refine ⟨e '' V, e.isOpenMap V hV,
    ⟨e.symm p, center_mem_starBall _ hr, e.apply_symm_apply _⟩, ?_, ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact hVU hx
  · exact transportAR (e.image V) (open_metricANR V hV)
      ⟨e.symm p, center_mem_starBall _ hr⟩ H hH h0 h1

end MO409299.FiveEdge

end


section

namespace MO409299

open Set OMA.S_mo_409299

universe u

/-- The five-edge complex, lifted to the universe of the proposed statement. -/
theorem fiveEdge_disproof : ¬ (type_of% @OMA.S_mo_409299.main.{u}) := by
  let e : FiveEdge.Space ≃ₜ ULift.{u} FiveEdge.Space := Homeomorph.ulift.symm
  have he : EpsilonSurjective (ULift.{u} FiveEdge.Space) := FiveEdge.epsilonSurjective.of_homeomorph e
  exact disproof_of_counterexample FiveEdge.ulift_metricAR FiveEdge.ulift_locallyMetricAR
    (no_convexity_of_epsilonSurjective FiveEdge.ulift_metricAR he)

end MO409299

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_409299.main) :=
  MO409299.fiveEdge_disproof

end

