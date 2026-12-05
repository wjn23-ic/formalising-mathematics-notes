module

public import Mathlib.Tactic

@[expose] public section

open BigOperators

-- 1. Store the lists of all states and actions directly in your MDP (or pass them in)
structure ComputableMDP (S A : Type*) where
  states : List S
  actions : List A
  P : S → A → S → Float
  R : S → A → S → Float
  γ : Float

-- 2. Fold over M.states (purely computable!)
def actionValue {S A : Type*} (M : ComputableMDP S A) (V : S → Float) (s : S) (a : A) : Float :=
  M.states.foldl (fun acc s' => acc + M.P s a s' * (M.R s a s' + M.γ * V s')) 0.0

-- 3. Fold over M.actions (purely computable!)
def bellmanOpt {S A : Type*} (M : ComputableMDP S A) (V : S → Float) (s : S) : Float :=
  M.actions.foldl (fun best a => max best (actionValue M V s a)) (-1e30)

-- 4. Value Iteration with memoization (stores V in a List so k=50 is instant)
def valueIteration {S A : Type*} [DecidableEq S]
    (M : ComputableMDP S A) (k : Nat) (V₀ : S → Float) : S → Float :=
  match k with
  | 0 => V₀
  | n + 1 =>
    let V_prev := valueIteration M n V₀
    -- Cache the values for all states at step n+1
    let table := M.states.map (fun s => (s, bellmanOpt M V_prev s))
    fun s => (table.find? (fun p => p.1 == s)).map Prod.snd |>.getD 0.0


abbrev GridState := Fin 3 × Fin 3

inductive Action | up | down | left | right
  deriving DecidableEq, Repr

def stepGrid (s : GridState) (a : Action) : GridState :=
  let (r, c) := s
  match a with
  | .up    => (⟨max 0 (r.val - 1), by omega⟩, c)
  | .down  => (⟨min 2 (r.val + 1), by omega⟩, c)
  | .left  => (r, ⟨max 0 (c.val - 1), by omega⟩)
  | .right => (r, ⟨min 2 (c.val + 1), by omega⟩)

def gridMDP : ComputableMDP GridState Action where
  states := (List.finRange 3).flatMap fun r => (List.finRange 3).map fun c => (r, c)
  actions := [.up, .down, .left, .right]
  P s a s' := if stepGrid s a == s' then 1.0 else 0.0
  R _ _ s' := if s' == (2, 2) then 10.0 else -1.0
  γ := 0.9

def V_zero : GridState → Float := fun _ => 0.0

def printGrid (V : GridState → Float) : List (List Float) :=
  (List.finRange 3).map fun r =>
    (List.finRange 3).map fun c => V (r, c)

#eval printGrid (valueIteration gridMDP 20 V_zero)
