/-
Copyright 2026 Hong Haomiao (洪浩淼).

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite

@[expose] public section

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `largestInducedBipartiteSubgraphSize G` is the size of a largest induced
bipartite subgraph of `G`. -/
noncomputable def largestInducedBipartiteSubgraphSize (G : SimpleGraph α) : ℕ :=
  sSup { n | ∃ s : Finset α, (G.induce s).IsBipartite ∧ s.card = n }

end SimpleGraph

namespace WrittenOnTheWallII.GraphConjecture26

open SimpleGraph

private abbrev V := Fin 82 ⊕ Fin 81

private def counterAdj : V → V → Prop
  | Sum.inl i, Sum.inl j => i ≠ j
  | Sum.inr i, Sum.inr j => i ≠ j
  | Sum.inl i, Sum.inr j => j.val < i.val
  | Sum.inr j, Sum.inl i => j.val < i.val

private instance : DecidableRel counterAdj := fun u v => by
  cases u <;> cases v <;> unfold counterAdj <;> infer_instance

private def counterGraph : SimpleGraph V where
  Adj := counterAdj
  symm := ⟨by
    rintro (i | i) (j | j) h
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    rintro (i | i) h
    · exact h rfl
    · exact h rfl⟩

private instance : DecidableRel counterGraph.Adj :=
  inferInstanceAs (DecidableRel counterAdj)

private lemma counterGraph_connected : counterGraph.Connected := by
  refine ⟨fun u v => ?_⟩
  have htop : ∀ w : V, counterGraph.Reachable w (Sum.inl ⟨81, by omega⟩) := by
    rintro (i | j)
    · by_cases hi : i = ⟨81, by omega⟩
      · subst hi; exact Reachable.refl _
      · exact Adj.reachable hi
    · exact Adj.reachable (show j.val < 81 by omega)
  exact (htop u).trans (htop v).symm

private lemma degree_inl (i : Fin 82) : counterGraph.degree (Sum.inl i) = 81 + i.val := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hmem : ∀ w : V, w ∈ counterGraph.neighborFinset (Sum.inl i) ↔
      (∃ i' : Fin 82, w = Sum.inl i' ∧ i' ≠ i) ∨ (∃ j : Fin 81, w = Sum.inr j ∧ j.val < i.val) := by
    rintro (i' | j)
    · rw [SimpleGraph.mem_neighborFinset]
      change counterAdj (Sum.inl i) (Sum.inl i') ↔ _
      simp [counterAdj, ne_comm]
    · rw [SimpleGraph.mem_neighborFinset]
      change counterAdj (Sum.inl i) (Sum.inr j) ↔ _
      simp [counterAdj]
  have hset : counterGraph.neighborFinset (Sum.inl i) =
      ((Finset.univ.erase i).image Sum.inl) ∪
      ((Finset.univ.filter fun j : Fin 81 => j.val < i.val).image Sum.inr) := by
    ext w
    rw [hmem, Finset.mem_union, Finset.mem_image, Finset.mem_image]
    simp [and_comm, eq_comm]
  rw [hset, Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_image_of_injective _ Sum.inr_injective,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have hfilt : (Finset.univ.filter fun j : Fin 81 => j.val < i.val).card = i.val := by
      have hbij : (Finset.univ.filter fun j : Fin 81 => j.val < i.val).image Fin.val =
          Finset.range i.val := by
        ext k
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact hj
        · intro hk; exact ⟨⟨k, by omega⟩, hk, rfl⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij, Finset.card_range]
    rw [hfilt]
  · rw [Finset.disjoint_left]
    intro w hw1 hw2
    rcases Finset.mem_image.mp hw1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hw2 with ⟨_, _, h⟩
    cases h

private lemma card_distinct_degrees_ge :
    82 ≤ (Finset.univ.image fun v : V => counterGraph.degree v).card := by
  let f : Fin 82 → ℕ := fun i => counterGraph.degree (Sum.inl i)
  have hsub : Finset.univ.image f ⊆ Finset.univ.image (fun v : V => counterGraph.degree v) := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨i, _, rfl⟩
    exact Finset.mem_image.mpr ⟨Sum.inl i, Finset.mem_univ _, rfl⟩
  have hinj : Function.Injective f := by
    intro i j hij
    have hi : f i = 81 + i.val := degree_inl i
    have hj : f j = 81 + j.val := degree_inl j
    exact Fin.ext (by omega)
  have hcard : (Finset.univ.image f).card = 82 := by
    rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ, Fintype.card_fin]
  calc
    82 = (Finset.univ.image f).card := hcard.symm
    _ ≤ (Finset.univ.image fun v : V => counterGraph.degree v).card := Finset.card_le_card hsub

private lemma card_le_four_of_bipartite (s : Finset V) (hs : (counterGraph.induce s).IsBipartite) :
    s.card ≤ 4 := by
  rcases hs with ⟨c⟩
  let sL : Finset (Fin 82) := Finset.univ.filter fun i => Sum.inl i ∈ s
  let sR : Finset (Fin 81) := Finset.univ.filter fun j => Sum.inr j ∈ s
  have hsplit : s = sL.image Sum.inl ∪ sR.image Sum.inr := by
    ext (i | j)
    · simp [sL, sR]
    · simp [sL, sR]
  have hL : sL.card ≤ 2 := by
    have hinj : Set.InjOn (fun i : Fin 82 => if hi : Sum.inl i ∈ s then c ⟨Sum.inl i, hi⟩ else 0)
        (sL : Set (Fin 82)) := by
      intro i hi j hj heq
      have hi' : Sum.inl i ∈ s := (Finset.mem_filter.mp hi).2
      have hj' : Sum.inl j ∈ s := (Finset.mem_filter.mp hj).2
      simp only [dite_eq_left hi', dite_eq_left hj'] at heq
      by_contra hne
      exact c.valid (show (counterGraph.induce s).Adj ⟨Sum.inl i, hi'⟩ ⟨Sum.inl j, hj'⟩ from hne) heq
    have hcard := Finset.card_le_card_of_injOn
      (fun i : Fin 82 => if hi : Sum.inl i ∈ s then c ⟨Sum.inl i, hi⟩ else 0)
      (fun _ _ => Finset.mem_univ _) hinj
    simpa using hcard
  have hR : sR.card ≤ 2 := by
    have hinj : Set.InjOn (fun j : Fin 81 => if hj : Sum.inr j ∈ s then c ⟨Sum.inr j, hj⟩ else 0)
        (sR : Set (Fin 81)) := by
      intro i hi j hj heq
      have hi' : Sum.inr i ∈ s := (Finset.mem_filter.mp hi).2
      have hj' : Sum.inr j ∈ s := (Finset.mem_filter.mp hj).2
      simp only [dite_eq_left hi', dite_eq_left hj'] at heq
      by_contra hne
      exact c.valid (show (counterGraph.induce s).Adj ⟨Sum.inr i, hi'⟩ ⟨Sum.inr j, hj'⟩ from hne) heq
    have hcard := Finset.card_le_card_of_injOn
      (fun j : Fin 81 => if hj : Sum.inr j ∈ s then c ⟨Sum.inr j, hj⟩ else 0)
      (fun _ _ => Finset.mem_univ _) hinj
    simpa using hcard
  calc s.card
      = (sL.image Sum.inl ∪ sR.image Sum.inr).card := by rw [hsplit]
    _ ≤ (sL.image Sum.inl).card + (sR.image Sum.inr).card := Finset.card_union_le _ _
    _ ≤ sL.card + sR.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ ≤ 2 + 2 := Nat.add_le_add hL hR
    _ = 4 := rfl

private lemma largestInducedBipartite_le_four :
    counterGraph.largestInducedBipartiteSubgraphSize ≤ 4 := by
  unfold SimpleGraph.largestInducedBipartiteSubgraphSize
  apply csSup_le
  · refine ⟨0, ∅, ?_, rfl⟩
    exact ⟨Coloring.mk (fun v => False.elim (by simpa using v.prop)) (fun {u} => False.elim (by simpa using u.prop))⟩
  · rintro n ⟨s, hs, rfl⟩
    exact card_le_four_of_bipartite s hs

private lemma three_lt_82_rpow : (3 : ℝ) < (82 : ℝ) ^ (1 / 4 : ℝ) := by
  have h1 : (3 : ℝ) ^ (4 : ℝ) < ((82 : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℝ) := by
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 82)]
    norm_num
  have h2 : (0 : ℝ) ≤ (82 : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by norm_num) _
  by_contra hle
  push Not at hle
  have h3 := Real.rpow_le_rpow h2 hle (by norm_num : (0 : ℝ) ≤ 4)
  linarith

open scoped Classical in
/--
WOWII Conjecture 26 claims that for a simple connected graph $G$,
$$b(G) \ge \left\lceil 1 + \mathrm{dd}(G)^{1/4} \right\rceil,$$
where $b(G)$ is the order of a largest induced bipartite subgraph and $\mathrm{dd}(G)$ is the number
of distinct vertex degrees. The statement assumes two vertices, since $K_1$ gives $1 \ge 2$.

The claim is false.
-/
theorem conjecture26 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      ⌈1 + ((Finset.univ.image fun v => G.degree v).card : ℝ) ^ (1 / 4 : ℝ)⌉ ≤
        (G.largestInducedBipartiteSubgraphSize : ℤ) := by
  intro hall
  have hbound := hall V counterGraph counterGraph_connected
  have hdd : (82 : ℝ) ≤ ((Finset.univ.image fun v : V => counterGraph.degree v).card : ℝ) := by
    exact_mod_cast card_distinct_degrees_ge
  have hrpow : (82 : ℝ) ^ (1 / 4 : ℝ) ≤
      ((Finset.univ.image fun v : V => counterGraph.degree v).card : ℝ) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow (by norm_num) hdd (by norm_num)
  have hgt4 : (4 : ℝ) < 1 + ((Finset.univ.image fun v : V => counterGraph.degree v).card : ℝ) ^ (1 / 4 : ℝ) := by
    linarith [three_lt_82_rpow]
  have hceil : (5 : ℤ) ≤
      ⌈1 + ((Finset.univ.image fun v : V => counterGraph.degree v).card : ℝ) ^ (1 / 4 : ℝ)⌉ := by
    have h4lt : (4 : ℤ) < ⌈1 + ((Finset.univ.image fun v : V => counterGraph.degree v).card : ℝ) ^ (1 / 4 : ℝ)⌉ :=
      Int.lt_ceil.mpr (by exact_mod_cast hgt4)
    omega
  have hb : (counterGraph.largestInducedBipartiteSubgraphSize : ℤ) ≤ 4 := by
    exact_mod_cast largestInducedBipartite_le_four
  omega

end WrittenOnTheWallII.GraphConjecture26
