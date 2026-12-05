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

lemma average_is_bounded {t : Finset A} : t ⊂ t := by
  sorry

lemma max_diff_still_less {t : Finset A} : t ⊂ t := by
  sorry

lemma average_preserves_order {t : Finset A} : t ⊂ t := by
  sorry
end MDP

