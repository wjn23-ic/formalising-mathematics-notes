/-
Copyright (c) 2026 Wei Jia Ng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Wei Jia Ng
-/
module

public import Mathlib.Tactic

/-!
# Value Iteration and Q-Learning

Reinforcement learning (RL) tries to answer this question:
Given a sequential decision making problem where outcomes are uncertain,
how can we find the (optimal) policy that lets us maximise our returns?
Q-learning is one such algorithm that tries to iterate towards such an optimal
policy, given sampled experience, using the update
`Q(St,At) ← Q(St,At) + α [︁Rt+1 +γ max_a Q(St+1,a) − Q(St,At)]︁`.

We aim to verify that the policy Q-learning is iterating towards is the best
policy. We break this into two parts:

1. (Value iteration) For a finite MDP with `γ < 1`, the Bellman optimality
   equation has a unique solution `V*`. We show value iteration converges to it from any
   starting table, and the greedy policy with respect to `V*` is an optimal policy.

2. (Q-learning connection) In reality, we often do not have access to a perfect
   model (the transition probabilities `P`), which value iteration needs to
   calculate `V*` exactly. We instead use sampled experience to update towards
   `R + γ max_a Q(S', a)`, where `S'` is the next state observed.
   We show that the average of this target over all the possible next states is
   exactly the value iteration update. The averaged update converges to
   `Q*`, and the greedy policy for `Q*` is optimal.

We do not prove that the sampled, noisy Q-learning algorithm converges with
probability 1; that needs probability theory on random sequences.

## Main definitions

* MDP. S: set of states (all possible situations).
  A: set of actions (all possible decisions).
  P(s′ | s,a) ≥ 0 with ∑︁ s′ P(s′ | s,a) = 1 for each (s,a):
  transition probabilities, how actions change states (Pr[St+1 = s′ | St = s,At = a]).
  R(s,a,s′): reward function, the immediate feedback for a transition.
  A terminal state is one that only transitions to itself with reward 0.
* Discounted return. Gt = Rt+1 +γRt+2 +γ2Rt+3 +···
* Policy. π(a | s) ≥ 0 with ∑︁ aπ(a | s) = 1: the probability of choosing action a in state s.
* State value function. The value of state s under policy π is the expected return,
  Vπ(s) = E[Gt | St = s,π].
* Action value function. The value of taking action a in state s under policy π,
  Qπ(s,a) = E[Gt | St = s,At = a,π].
* Better policy. π ≥ π′ if Vπ(s) ≥ Vπ′(s) for all states s ∈ S.
  A policy π∗ is optimal if π∗ ≥π for every policy π.

## Main results

*
*
*

## References

-/

@[expose] public section



/-- A finite Markov Decision Process (MDP) with states `S` and actions `A` has: -/
structure MDP (S A : Type*) [Fintype S] where
  /-- Transition probability `P(s' | s, a)`. -/
  prob : S → A → S → ℝ
  /-- Reward `R(s, a, s')`. -/
  reward : S → A → S → ℝ
  /-- Discount factor. -/
  γ : ℝ
  /-- Transition probabilities are nonnegative. -/
  prob_nonneg : ∀ s a s', 0 ≤ prob s a s'
  /-- For each state and action, the probabilities over next states sum to one. -/
  prob_sum_one : ∀ s a, ∑ s', prob s a s' = 1
  γ_nonneg : 0 ≤ γ
  γ_lt_one : γ < 1

/-- A policy: `prob s a` is the probability of choosing action `a` in state `s`. -/
structure Policy (S A : Type*) [Fintype A] where
  prob : S → A → ℝ
  /-- Probabilities are nonnegative. -/
  prob_nonneg : ∀ s a, 0 ≤ prob s a
  /-- In each state, the probabilities over actions sum to one. -/
  prob_sum_one : ∀ s, ∑ a, prob s a = 1


namespace MDP

variable {S A : Type*} [Fintype S] (M : MDP S A)

-- Definition 3 (Action value from a table, and the two updates). qV, B and Bπ as in Section 2.
-- but basically policy to update based on bellman's equation on action value
-- (instead of state action value?)?
/-- Action-value table: q_V(s, a) -/
def actionValue (V : S → ℝ) (s : S) (a : A) : ℝ :=
  ∑ s' : S, M.prob s a s' * (M.reward s a s' + M.γ * V s')

/-- Value iteration update: (B V)(s) = max_a q_V(s, a) -/
def optUpdate [Fintype A] [Nonempty A] (V : S → ℝ) (s : S) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun a => M.actionValue V s a)

/-- Policy update: (B_π V)(s) = ∑_a π(a | s) * q_V(s, a) -/
def policyUpdate [Fintype A] (π : Policy S A) (V : S → ℝ) (s : S) : ℝ :=
  ∑ a : A, π.prob s a * actionValue M V s a


/-- API lemma 1: averages stay bounded. -/
lemma average_is_bounded {ι : Type*} (s : Finset ι) (p x : ι → ℝ) (c : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hsum : ∑ i ∈ s, p i = 1)
    (hx : ∀ i ∈ s, |x i| ≤ c) :
    |∑ i ∈ s, p i * x i| ≤ c := by
  calc |∑ i ∈ s, p i * x i|
      ≤ ∑ i ∈ s, |p i * x i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ s, p i * |x i| := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [abs_mul, abs_of_nonneg (hp i hi)]
    _ ≤ ∑ i ∈ s, p i * c := by
        apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_left (hx i hi) (hp i hi)
    _ = c := by rw [← Finset.sum_mul, hsum, one_mul]

/-- API lemma 2: a max moves by at most the biggest change in its inputs. -/
lemma max_diff_still_less [Fintype A] [Nonempty A] (f g : A → ℝ) (c : ℝ)
    (h : ∀ a, |f a - g a| ≤ c) :
    |Finset.univ.sup' Finset.univ_nonempty f
      - Finset.univ.sup' Finset.univ_nonempty g| ≤ c := by
  suffices key : ∀ f' g' : A → ℝ, (∀ a, |f' a - g' a| ≤ c) →
      Finset.univ.sup' Finset.univ_nonempty f'
        ≤ Finset.univ.sup' Finset.univ_nonempty g' + c by
    rw [abs_sub_le_iff]
    constructor
    · linarith [key f g h]
    · linarith [key g f (fun a => by rw [abs_sub_comm]; exact h a)]
  intro f' g' h'
  apply Finset.sup'_le
  intro a _
  suffices h2 : g' a ≤ Finset.univ.sup' Finset.univ_nonempty g' by
    linarith [(abs_le.mp (h' a)).2] -- can also push both inside linarith
  exact Finset.le_sup' g' (Finset.mem_univ a)

/-- API lemma 3: averages preserve order. -/
lemma average_preserves_order {ι : Type*} (s : Finset ι) (p x y : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hxy : ∀ i ∈ s, x i ≤ y i) :
    ∑ i ∈ s, p i * x i ≤ ∑ i ∈ s, p i * y i := by
  apply Finset.sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_left (hxy i hi) (hp i hi)

/-- Sup-norm distance: d(V, W) = max_s |V s - W s|. -/
def d [Nonempty S] (V W : S → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun s => |V s - W s|)

/-- Each pointwise gap is at most d(V, W). -/
lemma abs_sub_le_d [Nonempty S] (V W : S → ℝ) (s : S) :
    |V s - W s| ≤ d V W :=
  Finset.le_sup' (fun s => |V s - W s|) (Finset.mem_univ s)

/-- Lemma 1 (Action values): |q_V(s,a) - q_W(s,a)| ≤ γ d(V,W). -/
lemma actionValue_diff [Nonempty S] (V W : S → ℝ) (s : S) (a : A) :
    |M.actionValue V s a - M.actionValue W s a| ≤ M.γ * d V W := by
  calc |M.actionValue V s a - M.actionValue W s a|
      = |M.γ * ∑ s', M.prob s a s' * (V s' - W s')| := by
        unfold actionValue
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro s' _
        ring
    _ = M.γ * |∑ s', M.prob s a s' * (V s' - W s')| := by
        rw [abs_mul, abs_of_nonneg M.γ_nonneg]
    _ ≤ M.γ * d V W := by
        apply mul_le_mul_of_nonneg_left _ M.γ_nonneg
        exact average_is_bounded Finset.univ (M.prob s a) (fun s' => V s' - W s')
          (d V W) (fun s' _ => M.prob_nonneg s a s') (M.prob_sum_one s a)
          (fun s' _ => abs_sub_le_d V W s')

/-- Lemma 2 (Value iteration shrinks gaps): d(BV, BW) ≤ γ d(V,W). -/
lemma optUpdate_contraction [Fintype A] [Nonempty A] [Nonempty S] (V W : S → ℝ) :
    d (M.optUpdate V) (M.optUpdate W) ≤ M.γ * d V W := by
  refine Finset.sup'_le _ _ ?_
  intro s _
  exact max_diff_still_less (fun a => M.actionValue V s a) (fun a => M.actionValue W s a)
    (M.γ * d V W) (fun a => M.actionValue_diff V W s a)

/-- Lemma 3 (Same for a fixed policy): d(B_π V, B_π W) ≤ γ d(V,W). -/
lemma policyUpdate_contraction [Fintype A] [Nonempty S] (π : Policy S A)
    (V W : S → ℝ) :
    d (M.policyUpdate π V) (M.policyUpdate π W) ≤ M.γ * d V W := by
  refine Finset.sup'_le _ _ ?_
  intro s _
  calc |M.policyUpdate π V s - M.policyUpdate π W s|
      = |∑ a, π.prob s a * (M.actionValue V s a - M.actionValue W s a)| := by
        unfold policyUpdate
        rw [← Finset.sum_sub_distrib]
        congr 1
        apply Finset.sum_congr rfl
        intro a _
        ring
    _ ≤ M.γ * d V W :=
        average_is_bounded Finset.univ (π.prob s)
          (fun a => M.actionValue V s a - M.actionValue W s a) (M.γ * d V W)
          (fun a _ => π.prob_nonneg s a) (π.prob_sum_one s)
          (fun a _ => M.actionValue_diff V W s a)

-- should do a section header for existence, uniqueness, convergence?
/-- d is nonnegative. -/
lemma d_nonneg [Nonempty S] (V W : S → ℝ) : 0 ≤ d V W :=
  (abs_nonneg _).trans (abs_sub_le_d V W (Classical.arbitrary S))

/-- Our `d` is Mathlib's sup-metric on `S → ℝ`. -/
lemma dist_eq_d [Nonempty S] (V W : S → ℝ) : dist V W = d V W := by
  apply le_antisymm
  · apply (dist_pi_le_iff (d_nonneg V W)).2
    intro s
    rw [Real.dist_eq]
    exact abs_sub_le_d V W s
  · refine Finset.sup'_le _ _ ?_
    intro s _
    rw [← Real.dist_eq]
    exact dist_le_pi_dist V W s

/-- B is a contraction in Mathlib's sense, with constant γ. -/
lemma optUpdate_contracting [Fintype A] [Nonempty A] [Nonempty S] :
    ContractingWith ⟨M.γ, M.γ_nonneg⟩ M.optUpdate :=
  ⟨NNReal.coe_lt_coe.mp (by simpa using M.γ_lt_one),
   LipschitzWith.of_dist_le_mul (fun V W => by
     rw [dist_eq_d, dist_eq_d]
     exact M.optUpdate_contraction V W)⟩

/-- Uniqueness: two fixed points of B are equal. -/
lemma fixed_unique [Fintype A] [Nonempty A] [Nonempty S] {V W : S → ℝ}
    (hV : M.optUpdate V = V) (hW : M.optUpdate W = W) : V = W := by
  suffices h0 : d V W ≤ 0 by
    exact dist_eq_zero.mp
      (le_antisymm (by rw [dist_eq_d]; exact h0) dist_nonneg)
  suffices hle : d V W ≤ M.γ * d V W by
    nlinarith [d_nonneg V W, M.γ_lt_one]
  calc d V W
      = d (M.optUpdate V) (M.optUpdate W) := by rw [hV, hW]
    _ ≤ M.γ * d V W := M.optUpdate_contraction V W

/-- The rate: d(B^k V₀, V*) ≤ γ^k d(V₀, V*). -/
lemma iterate_dist_le [Fintype A] [Nonempty A] [Nonempty S] {Vstar : S → ℝ}
    (hfix : M.optUpdate Vstar = Vstar) (V0 : S → ℝ) (k : ℕ) :
    d (M.optUpdate^[k] V0) Vstar ≤ M.γ ^ k * d V0 Vstar := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc d (M.optUpdate^[k + 1] V0) Vstar
        = d (M.optUpdate (M.optUpdate^[k] V0)) (M.optUpdate Vstar) := by
          rw [Function.iterate_succ_apply', hfix]
      _ ≤ M.γ * d (M.optUpdate^[k] V0) Vstar :=
          M.optUpdate_contraction _ _
      _ ≤ M.γ * (M.γ ^ k * d V0 Vstar) :=
          mul_le_mul_of_nonneg_left ih M.γ_nonneg
      _ = M.γ ^ (k + 1) * d V0 Vstar := by ring

/-- Theorem 3 (existence and uniqueness): B has exactly one fixed table V*. -/
theorem exists_unique_fixedPoint [Fintype A] [Nonempty A] [Nonempty S] :
    ∃! Vstar : S → ℝ, M.optUpdate Vstar = Vstar :=
  ⟨ContractingWith.fixedPoint M.optUpdate M.optUpdate_contracting,
   ContractingWith.fixedPoint_isFixedPt M.optUpdate_contracting,
   fun W hW => M.fixed_unique (V := W) hW
     (ContractingWith.fixedPoint_isFixedPt M.optUpdate_contracting)⟩

/-- Banach for tables: any `T` with `d (T V) (T W) ≤ γ d V W` has a unique fixed
point, and iterating `T` from any start converges to it at rate `γ^k`. -/
theorem banach_tables [Nonempty S] (T : (S → ℝ) → (S → ℝ))
    (hT : ∀ V W, d (T V) (T W) ≤ M.γ * d V W) :
    (∃! Vstar : S → ℝ, T Vstar = Vstar) ∧
    ∀ Vstar : S → ℝ, T Vstar = Vstar → ∀ V0 : S → ℝ,
      Filter.Tendsto (fun k => T^[k] V0) Filter.atTop (nhds Vstar) ∧
      ∀ k, d (T^[k] V0) Vstar ≤ M.γ ^ k * d V0 Vstar :=
  sorry
--  ⟨M.exists_unique_of_d T hT, fun _ hfix V0 => M.converges_of_d T hT hfix V0⟩

/-- Theorem 3 (V*). -/
theorem theorem3 [Fintype A] [Nonempty A] [Nonempty S] :
    (∃! Vstar : S → ℝ, M.optUpdate Vstar = Vstar) ∧
    ∀ Vstar, M.optUpdate Vstar = Vstar → ∀ V0,
      Filter.Tendsto (fun k => M.optUpdate^[k] V0) Filter.atTop (nhds Vstar) ∧
      ∀ k, d (M.optUpdate^[k] V0) Vstar ≤ M.γ ^ k * d V0 Vstar :=
  M.banach_tables M.optUpdate M.optUpdate_contraction

/-- Theorem 4 (Vπ). -/
theorem theorem4 [Fintype A] [Nonempty S] (π : Policy S A) :
    (∃! Vπ : S → ℝ, M.policyUpdate π Vπ = Vπ) ∧
    ∀ Vπ, M.policyUpdate π Vπ = Vπ → ∀ V0,
      Filter.Tendsto (fun k => (M.policyUpdate π)^[k] V0) Filter.atTop (nhds Vπ) ∧
      ∀ k, d ((M.policyUpdate π)^[k] V0) Vπ ≤ M.γ ^ k * d V0 Vπ :=
  M.banach_tables (M.policyUpdate π) (M.policyUpdate_contraction π)

end MDP
