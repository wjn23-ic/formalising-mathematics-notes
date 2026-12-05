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
section BanachTable
variable [Nonempty S] (T : (S → ℝ) → (S → ℝ))
  (hT : ∀ V W, d (T V) (T W) ≤ M.γ * d V W)
include hT

lemma contracting_of_d : ContractingWith ⟨M.γ, M.γ_nonneg⟩ T := sorry
lemma fixed_unique_of_d {V W : S → ℝ} (hV : T V = V) (hW : T W = W) : V = W := by sorry
lemma iterate_dist_le_of_d {Vstar : S → ℝ} (hfix : T Vstar = Vstar)
    (V0 : S → ℝ) (k : ℕ) :
    d (T^[k] V0) Vstar ≤ M.γ ^ k * d V0 Vstar := by sorry
lemma exists_unique_of_d : ∃! Vstar : S → ℝ, T Vstar = Vstar := sorry

lemma converges_of_d {Vstar : S → ℝ} (hfix : T Vstar = Vstar) (V0 : S → ℝ) :
    Filter.Tendsto (fun k => T^[k] V0) Filter.atTop (nhds Vstar) ∧
    ∀ k, d (T^[k] V0) Vstar ≤ M.γ ^ k * d V0 Vstar := by sorry
/-- One-step stopping rule: d(TV, V) < θ → d(TV, V*) ≤ γθ/(1-γ). -/
lemma stopping_of_d {Vstar : S → ℝ} (hfix : T Vstar = Vstar) (V : S → ℝ)
    {θ : ℝ} (h : d (T V) V < θ) :
    d (T V) Vstar ≤ M.γ * θ / (1 - M.γ) := by sorry

end BanachTable

/-- Banach for tables: any `T` with `d (T V) (T W) ≤ γ d V W` has a unique fixed
point, and iterating `T` from any start converges to it at rate `γ^k`. -/
theorem banach_tables [Nonempty S] (T : (S → ℝ) → (S → ℝ))
    (hT : ∀ V W, d (T V) (T W) ≤ M.γ * d V W) :
    (∃! Vstar : S → ℝ, T Vstar = Vstar) ∧
    ∀ Vstar : S → ℝ, T Vstar = Vstar → ∀ V0 : S → ℝ,
      Filter.Tendsto (fun k => T^[k] V0) Filter.atTop (nhds Vstar) ∧
      ∀ k, d (T^[k] V0) Vstar ≤ M.γ ^ k * d V0 Vstar :=
  ⟨M.exists_unique_of_d T hT, fun _ hfix V0 => M.converges_of_d T hT hfix V0⟩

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

lemma stopping_rule [Fintype A] [Nonempty A] [Nonempty S]
    {Vstar : S → ℝ} (hfix : M.optUpdate Vstar = Vstar) (V0 : S → ℝ) (k : ℕ) {θ : ℝ}
    (h : d (M.optUpdate^[k + 1] V0) (M.optUpdate^[k] V0) < θ) :
    d (M.optUpdate^[k + 1] V0) Vstar ≤ M.γ * θ / (1 - M.γ) := by
  rw [Function.iterate_succ_apply'] at h ⊢
  exact M.stopping_of_d M.optUpdate M.optUpdate_contraction hfix _ h

/-- Helper: q is monotone in the table (API lemma 3 and γ ≥ 0). -/
lemma actionValue_mono {V W : S → ℝ} (hVW : ∀ s, V s ≤ W s) (s : S) (a : A) :
    M.actionValue V s a ≤ M.actionValue W s a := by
  unfold actionValue
  exact average_preserves_order Finset.univ (M.prob s a)
    (fun s' => M.reward s a s' + M.γ * V s')
    (fun s' => M.reward s a s' + M.γ * W s')
    (fun s' _ => M.prob_nonneg s a s')
    (fun s' _ => add_le_add (le_rfl) (mul_le_mul_of_nonneg_left (hVW s') M.γ_nonneg))

/-- Lemma 5 (Order is preserved), for B. -/
lemma optUpdate_mono [Fintype A] [Nonempty A] {V W : S → ℝ}
    (hVW : ∀ s, V s ≤ W s) (s : S) :
    M.optUpdate V s ≤ M.optUpdate W s := by
  unfold optUpdate
  apply Finset.sup'_le
  intro a _
  exact le_trans (M.actionValue_mono hVW s a)
    (Finset.le_sup' (fun a => M.actionValue W s a) (Finset.mem_univ a))

/-- Lemma 5 (Order is preserved), for B_π. -/
lemma policyUpdate_mono [Fintype A] (π : Policy S A) {V W : S → ℝ}
    (hVW : ∀ s, V s ≤ W s) (s : S) :
    M.policyUpdate π V s ≤ M.policyUpdate π W s := by
  unfold policyUpdate
  exact average_preserves_order Finset.univ (π.prob s)
    (fun a => M.actionValue V s a) (fun a => M.actionValue W s a)
    (fun a _ => π.prob_nonneg s a)
    (fun a _ => M.actionValue_mono hVW s a)

/-- Lemma 6 (Average ≤ max): B_π V ≤ B V. -/
lemma policyUpdate_le_optUpdate [Fintype A] [Nonempty A] (π : Policy S A)
    (V : S → ℝ) (s : S) :
    M.policyUpdate π V s ≤ M.optUpdate V s := by
  unfold policyUpdate optUpdate
  calc ∑ a, π.prob s a * M.actionValue V s a
      ≤ ∑ a, π.prob s a *
          Finset.univ.sup' Finset.univ_nonempty (fun a => M.actionValue V s a) :=
        average_preserves_order Finset.univ (π.prob s)
          (fun a => M.actionValue V s a)
          (fun _ => Finset.univ.sup' Finset.univ_nonempty (fun a => M.actionValue V s a))
          (fun a _ => π.prob_nonneg s a)
          (fun a _ => Finset.le_sup' (fun a => M.actionValue V s a) (Finset.mem_univ a))
    _ = Finset.univ.sup' Finset.univ_nonempty (fun a => M.actionValue V s a) := by
        rw [← Finset.sum_mul, π.prob_sum_one s, one_mul]

/-- Helper: if V_π is fixed by B_π, then V_π ≤ B^k V_π for every k. -/
lemma le_optUpdate_iterate [Fintype A] [Nonempty A] (π : Policy S A)
    {Vπ : S → ℝ} (hπ : M.policyUpdate π Vπ = Vπ) (k : ℕ) :
    ∀ s, Vπ s ≤ (M.optUpdate^[k] Vπ) s := by
  induction k with
  | zero => intro s; simp
  | succ k ih =>
    intro s
    calc Vπ s = M.policyUpdate π Vπ s := (congrFun hπ s).symm
      _ ≤ M.optUpdate Vπ s := M.policyUpdate_le_optUpdate π Vπ s
      _ ≤ M.optUpdate (M.optUpdate^[k] Vπ) s := M.optUpdate_mono ih s
      _ = (M.optUpdate^[k + 1] Vπ) s := by rw [Function.iterate_succ_apply']

/-- Theorem 5 (No policy beats V*): V_π(s) ≤ V*(s). -/
theorem policy_le_optimal [Fintype A] [Nonempty A] [Nonempty S] (π : Policy S A)
    {Vπ Vstar : S → ℝ} (hπ : M.policyUpdate π Vπ = Vπ)
    (hstar : M.optUpdate Vstar = Vstar) (s : S) :
    Vπ s ≤ Vstar s :=
  ge_of_tendsto'
    ((tendsto_pi_nhds.mp (M.theorem3.2 Vstar hstar Vπ).1) s)
    (fun k => M.le_optUpdate_iterate π hπ k s)

/-- A maximising action for q_V(s, ·), chosen with `Finset.exists_max_image`. -/
noncomputable def greedyAction [Fintype A] [Nonempty A] (V : S → ℝ) (s : S) : A :=
  Classical.choose
    (Finset.exists_max_image Finset.univ (fun a => M.actionValue V s a)
      Finset.univ_nonempty)

/-- The chosen action really does maximise q_V(s, ·). -/
lemma actionValue_le_greedyAction [Fintype A] [Nonempty A] (V : S → ℝ) (s : S) (a : A) :
    M.actionValue V s a ≤ M.actionValue V s (M.greedyAction V s) :=
  (Classical.choose_spec
    (Finset.exists_max_image Finset.univ (fun a => M.actionValue V s a)
      Finset.univ_nonempty)).2 a (Finset.mem_univ a)

open Classical in
/-- Definition 4 (Greedy policy): π_V(a | s) = 1 on the chosen action, 0 elsewhere. -/
noncomputable def greedyPolicy [Fintype A] [Nonempty A] (V : S → ℝ) : Policy S A where
  prob s a := if a = M.greedyAction V s then 1 else 0
  prob_nonneg s a := by
    split_ifs <;> norm_num
  prob_sum_one s := by
    simp

open Classical in
/-- Lemma 7: B_{π_V} V = B V. -/
lemma greedyPolicy_update [Fintype A] [Nonempty A] (V : S → ℝ) (s : S) :
    M.policyUpdate (M.greedyPolicy V) V s = M.optUpdate V s := by
  unfold policyUpdate optUpdate
  calc ∑ a, (M.greedyPolicy V).prob s a * M.actionValue V s a
      = M.actionValue V s (M.greedyAction V s) := by
        simp [greedyPolicy]
    _ = Finset.univ.sup' Finset.univ_nonempty (fun a => M.actionValue V s a) :=
        le_antisymm
          (Finset.le_sup' (fun a => M.actionValue V s a) (Finset.mem_univ _))
          (Finset.sup'_le _ _ (fun a _ => M.actionValue_le_greedyAction V s a))

/-- Step 1: V* is left unchanged by B_π, where π = π_{V*}. -/
lemma greedyPolicy_fixed [Fintype A] [Nonempty A] {Vstar : S → ℝ}
    (hstar : M.optUpdate Vstar = Vstar) :
    M.policyUpdate (M.greedyPolicy Vstar) Vstar = Vstar := by
  funext s
  rw [M.greedyPolicy_update Vstar s]
  exact congrFun hstar s

/-- Theorem 6 (V_{π_{V*}} = V*): the fixed point of B_π for π = π_{V*} is V*. -/
theorem greedyPolicy_value [Fintype A] [Nonempty A] [Nonempty S] {Vstar : S → ℝ}
    (hstar : M.optUpdate Vstar = Vstar) {Vπ : S → ℝ}
    (hπ : M.policyUpdate (M.greedyPolicy Vstar) Vπ = Vπ) :
    Vπ = Vstar :=
  (M.theorem4 (M.greedyPolicy Vstar)).1.unique hπ (M.greedyPolicy_fixed hstar)

/-- Theorem 6 (optimality): V_{π'}(s) ≤ V_{π_{V*}}(s) for every policy π'. -/
theorem greedyPolicy_optimal [Fintype A] [Nonempty A] [Nonempty S] {Vstar : S → ℝ}
    (hstar : M.optUpdate Vstar = Vstar) {Vπ : S → ℝ}
    (hπ : M.policyUpdate (M.greedyPolicy Vstar) Vπ = Vπ)
    (π' : Policy S A) {Vπ' : S → ℝ} (hπ' : M.policyUpdate π' Vπ' = Vπ') (s : S) :
    Vπ' s ≤ Vπ s := by
  rw [M.greedyPolicy_value hstar hπ]
  exact M.policy_le_optimal π' hπ' hstar s
end MDP
