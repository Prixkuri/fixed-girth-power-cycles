import Erdos64.FixedGirthConclusion

open SimpleGraph
open Erdos64.FixedOrdinaryGirth
namespace Section45Audit
universe u

-- The paper states the girth hypothesis without distinguishing the acyclic case.
theorem ordinaryGirthReading {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (δ : ∀ v, 3 ≤ G.degree v) (g : ℕ) :
    g ≤ G.girth ↔ ∀ v (p : G.Walk v v), p.IsCycle → g ≤ p.length := by
  constructor
  · exact fun h _ _ hp => h.trans (girth_le_length hp)
  · intro allCycles
    obtain ⟨v,p,hp,hg⟩ := exists_girth_eq_length.mpr
      (Erdos64.HighEvenGirth.not_acyclic_of_min_two (G := G) (fun v => by have := δ v; omega))
    rw [hg]
    exact allCycles v p hp

-- A standard cycle graph embeds, allowing chords in the host graph.
theorem powerCycleReading {V : Type u} (G : SimpleGraph V) :
    Erdos64.HasPowerCycle G ↔ ∃ k : ℕ, 2 ≤ k ∧ SimpleGraph.cycleGraph (2^k) ⊑ G := by
  constructor
  · rintro ⟨k,hk,cycle⟩
    have four : 4 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    exact ⟨k,hk,(SimpleGraph.cycleGraph_isContained_iff (by omega)).mpr cycle⟩
  · rintro ⟨k,hk,copy⟩
    have four : 4 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    exact ⟨k,hk,(SimpleGraph.cycleGraph_isContained_iff (by omega)).mp copy⟩

private theorem evenCount {V : Type u} {G : SimpleGraph V} {m : ℕ} {base : Fin m → V}
    (C : (i : Fin m) → G.Walk (base i) (base i)) (simple : ∀ i, (C i).IsCycle)
    (apart : ∀ i j, i ≠ j → ∀ v, v ∈ (C i).support → v ∉ (C j).support)
    (X : Finset V) (hit : ∀ v (p : G.Walk v v), p.IsCycle → Odd p.length →
      ∃ x ∈ X, x ∈ p.support) :
    m ≤ (Finset.univ.filter (fun i => Even (C i).length)).card + X.card := by
  classical
  let Q := Finset.univ.filter (fun i => Odd (C i).length)
  have pick (i : ↥Q) : ∃ x : ↥X, x.val ∈ (C i.val).support := by
    obtain ⟨x,hx,hc⟩ := hit _ _ (simple i.val) (Finset.mem_filter.mp i.property).2
    exact ⟨⟨x,hx⟩,hc⟩
  choose f mem using pick
  have bound : Q.card ≤ X.card := by
    apply Finset.card_le_card_of_injective (f := f)
    intro i j eq
    apply Subtype.ext
    by_contra ne
    exact apart i.val j.val ne _ (mem i) (eq ▸ mem j)
  have partition := (Finset.univ : Finset (Fin m)).filter_card_add_filter_neg_card_eq_card
    (fun i => Odd (C i).length)
  simp only [Nat.not_odd_iff_even,Finset.card_univ,Fintype.card_fin] at partition
  change (Finset.univ.filter (fun i => Odd (C i).length)).card ≤ X.card at bound
  omega

-- All constants precede the arbitrary finite graph. Every witness below is an actual walk.
theorem paper45 : ∃ g L : ℕ, ∃ c : ℝ, 0 < c ∧
    ∀ {V : Type u} [Finite V] [Nonempty V] (G : SimpleGraph V),
    (∀ v, 3 ≤ Nat.card (G.neighborSet v)) →
    let power := ∃ k : ℕ, 2 ≤ k ∧ ∃ v, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 2^k
    ((∀ v (p : G.Walk v v), p.IsCycle → g ≤ p.length) → power) ∧
    (¬power → ∃ m : ℕ, ∃ base : Fin m → V, ∃ C : (i : Fin m) → G.Walk (base i) (base i),
      c * Nat.card V ≤ m ∧ (∀ i, (C i).IsCycle ∧ (C i).length ≤ L) ∧
      (∀ i j, i ≠ j → ∀ v, v ∈ (C i).support → v ∉ (C j).support) ∧
      (∀ x, (∀ v (p : G.Walk v v), p.IsCycle → Odd p.length → x ∈ p.support) →
        ∀ i j, Odd (C i).length → Odd (C j).length → i = j) ∧
      (∀ X : Finset V, (∀ v (p : G.Walk v v), p.IsCycle → Odd p.length →
        ∃ x ∈ X, x ∈ p.support) → c * Nat.card V - X.card ≤
        ((Finset.univ.filter (fun i => Even (C i).length)).card : ℝ))) := by
  classical
  obtain ⟨g, threshold⟩ := fixed_girth_general.{u}
  obtain ⟨L,c,pos,packing⟩ := linear_short_cycle_packing.{u}
  refine ⟨g,L,c,pos,?_⟩
  intro V _ _ G hmin
  letI := Fintype.ofFinite V
  have δ (v : V) : 3 ≤ G.degree v := by
    simpa only [Nat.card_eq_fintype_card,G.card_neighborSet_eq_degree] using hmin v
  constructor
  · intro girth
    exact threshold G ((ordinaryGirthReading G δ g).mpr girth) δ
  · intro noPower
    obtain ⟨P,good,apart,many⟩ := packing G δ noPower
    let index : Fin P.card ≃ ↥P := (Fintype.equivFinOfCardEq (Fintype.card_coe P)).symm
    choose base C simple short vertices using fun i : Fin P.card =>
      good (index i).val (index i).property
    have belongs (i) (v) (hv : v ∈ (C i).support) : v ∈ (index i).val := by
      rw [← vertices i,List.mem_toFinset]
      rw [(C i).support_eq_cons,List.mem_cons] at hv
      exact hv.elim (fun h => h ▸ (C i).end_mem_tail_support (simple i).not_nil) id
    have disjoint (i j) (ne : i ≠ j) (v) (hi : v ∈ (C i).support) (hj : v ∈ (C j).support) : False :=
      Finset.disjoint_left.mp (apart _ (index i).property _ (index j).property
        (fun eq => ne (index.injective (Subtype.ext eq)))) (belongs i v hi) (belongs j v hj)
    refine ⟨P.card,base,C,by simpa only [Nat.card_eq_fintype_card] using many,
      fun i => ⟨simple i,short i⟩,disjoint,?_,?_⟩
    · intro x hit i j oi oj
      by_contra ne
      exact disjoint i j ne x (hit _ _ (simple i) oi) (hit _ _ (simple j) oj)
    · intro X hit
      have cnt := evenCount C simple disjoint X hit
      rw [Nat.card_eq_fintype_card]
      exact sub_le_iff_le_add.mpr (many.trans (by exact_mod_cast cnt))

#print axioms paper45

/-- Order-independent girth and order thresholds, in the notation of the
paper. This version uses square-root-log local expansion and marks on all
cycles of length at least six. The cycle length cutoff is unrounded. -/
theorem expanderPaperReading (b : ℕ) (c K : ℝ) (hc : 0 < c) (hK : 0 < K) :
    ∃ g n₀ : ℕ, ∀ {V : Type u} [Fintype V] [Nonempty V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      let m := Fintype.card V
      let s := scale m
      let L := Real.logb 2 s
      let T := ⌈Real.exp (L^8)⌉₊
      g ≤ G.girth → n₀ ≤ m →
      (∀ x, 2 ≤ G.degree x ∧ G.degree x ≤ b) →
      (∀ S : Finset V, S.Nonempty → S.card ≤ T →
        c / Real.sqrt (scale S.card) * S.card ≤ (outsideNeighbors G Finset.univ S).card) →
      (∀ S : Finset V, S.Nonempty → 2*S.card ≤ m →
        c / s^2 * S.card ≤ (outsideNeighbors G Finset.univ S).card) →
      (∀ X : Finset V, X.card ≤ T → ∃ t : ℕ, (t : ℝ) ≤ K*L ∧
        Erdos64.HasCycleLength (G.induce ((Finset.univ \ X : Finset V) : Set V)) t) →
      (∀ {v : V} (p : G.Walk v v) [NeZero p.length], p.IsCycle → 6 ≤ p.length →
        ∃ B : Finset (ZMod p.length), (∀ i ∈ B, 3 ≤ G.degree (p.getVert i.val)) ∧
          49*p.length ≤ 100*B.card ∧ ∀ i : ZMod p.length, i ∈ B ∨ i+1 ∈ B ∨ i+2 ∈ B) →
      Erdos64.HasPowerCycle G := by
  classical
  let d := max (b+1) ⌈1/c⌉₊
  have db : b+1 ≤ d := le_max_left .. 
  have cd : 1 ≤ c*(d:ℝ) := by
    have h : 1/c ≤ (d:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right (b+1) ⌈1/c⌉₊))
    linarith [(div_le_iff₀ hc).mp h]
  obtain ⟨g,n,build⟩ := fixed_girth_expander_power_cycle d ⌈K⌉₊ (by omega)
  refine ⟨g,n,?_⟩
  intro V _ _ _ G _ m s L T girth order deg localGrowth globalGrowth short marks
  have convertBound (h z w : ℝ) (hz : 0 ≤ z) (hh : 0 ≤ h) (a : ℝ)
      (ha : a ≤ c*(d:ℝ)) (given : c/h*z ≤ w) : a/h*z ≤ w*d := by
    calc
      _ ≤ (c*d)/h*z := by gcongr
      _ = (c/h*z)*d := by ring
      _ ≤ _ := by gcongr
  apply build G girth order (fun x => ⟨(deg x).1,by have := (deg x).2; omega⟩)
  · intro S non lim
    exact convertBound _ _ _ (by positivity) (Real.sqrt_nonneg _) _ (by linarith) (localGrowth S non lim)
  · intro S non lim
    apply convertBound _ _ _ (by positivity) (sq_nonneg _) _ (by linarith)
    exact globalGrowth S non (by simpa [m] using lim)
  · intro X lim
    obtain ⟨t,ht,hcycle⟩ := short X (lim.trans (Nat.floor_le_ceil _))
    refine ⟨t,?_,hcycle⟩
    have hs : 1 ≤ s := scale_one_le Fintype.card_pos
    have hL : 0 ≤ L := Real.logb_nonneg (by norm_num) hs
    have hu : L ≤ (⌈1+L⌉₊ : ℝ) := (by linarith : L ≤ 1+L).trans (Nat.le_ceil _)
    exact_mod_cast ht.trans (mul_le_mul (Nat.le_ceil K) hu hL (by positivity))
  · exact marks

#print axioms expanderPaperReading

/-- Quantitative consequence of the actual stopping rule. The turn and
both leads together cost at most `overhead`; grouping discards at most
five units of raw span. All midpoint quantities here are doubled. -/
theorem groupedChainMidpoint {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k R gap threshold cost stride charge : ℕ}
    {centers : Finset V} {C : LiveChain G k R}
    (finished : FinishedChain G centers gap threshold cost stride charge C)
    (overhead : ℕ) :
    let width := 4 * (C.steps.count 1 / 4 + C.steps.count 2 / 2 + C.steps.count 4)
    threshold ≤ 2 * (C.base + overhead) + width + 5 ∧
    2 * (C.base + overhead) + width < threshold + stride + 2 * overhead ∧
    C.steps.length ≤ width + 4 := by
  obtain ⟨_, allowed, hit, stop, _⟩ := finished
  obtain ⟨upper, lower, count⟩ := grouped_span C.steps allowed
  dsimp only at upper lower count ⊢
  omega

/-- The same assembled ring realizes every admissible target in the
centered window. Errors and capacities are natural numbers in edge units.
The midpoint estimates are inputs, so this also applies to non-dyadic P. -/
theorem centeredRingWindow {V : Type*} {G : SimpleGraph V}
    (ss : List (RingSegment G)) (P error radius : ℕ)
    (apart : ss.Pairwise fun a b => Disjoint a.owned b.owned)
    (joins : ss.IsChain fun a b => a.dst = b.src)
    (wrap : ∀ a ∈ ss.getLast?, ∀ b ∈ ss.head?, a.dst = b.src) :
    let A := (ss.map RingSegment.base).sum
    let B := (ss.map RingSegment.capacity).sum
    4 ∣ A → A + 2*B ≤ P + error → P ≤ A + 2*B + error →
    radius + error ≤ 2*B →
    ∀ t : ℕ, 3 ≤ t → 4 ∣ t → P ≤ t + radius → t ≤ P + radius →
      Erdos64.HasCycleLength G t := by
  classical
  intro A B aligned capLeft capRight room t three four left right
  apply ring_cycle_interval ss t apart joins wrap three
  · change A ≤ t
    omega
  · change t ≤ A + 4*B
    omega
  · change t % 4 = A % 4
    omega

#print axioms groupedChainMidpoint
#print axioms centeredRingWindow
end Section45Audit
