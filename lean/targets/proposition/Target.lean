import Mathlib

universe u v

/-- A simple three-uniform hypergraph with a specified vertex type. -/
structure E593TripleSystem (V : Type u) where
  edges : Set (Set V)
  edge_size : ∀ e ∈ edges, e.ncard = 3

/-- A proper coloring has no monochromatic triple. -/
def E593Colorable {V : Type u} (H : E593TripleSystem V) (C : Type v) : Prop :=
  ∃ color : V → C, ∀ e ∈ H.edges, ¬ ∃ c : C, ∀ x ∈ e, color x = c

/-- Containment by an injective map preserving each triple. -/
def E593Contains {W : Type v} {V : Type u}
    (F : E593TripleSystem W) (H : E593TripleSystem V) : Prop :=
  ∃ f : W ↪ V, ∀ e ∈ F.edges, Set.image (fun w => f w) e ∈ H.edges

/-- The finite system occurs in every uncountably chromatic triple system. -/
def E593Obligatory {W : Type} (F : E593TripleSystem W) : Prop :=
  ∀ (V : Type u) (H : E593TripleSystem V), ¬ E593Colorable H ℕ → E593Contains F H

def E593Linear {V : Type u} (H : E593TripleSystem V) : Prop :=
  ∀ e ∈ H.edges, ∀ f ∈ H.edges, e ≠ f → (e ∩ f).ncard ≤ 1

/-- The Levi graph represents vertices and hyperedges by distinct types of nodes. -/
def E593Levi {W : Type u} (F : E593TripleSystem W) : SimpleGraph (W ⊕ ↥F.edges) where
  Adj a b :=
    match a, b with
    | .inl v, .inr e => v ∈ e.val
    | .inr e, .inl v => v ∈ e.val
    | _, _ => False
  symm := by
    intro a b h
    cases a <;> cases b <;> exact h
  loopless := ⟨by
    intro a
    cases a <;> exact id⟩

def E593EachEdgeMeetsBridge {W : Type u} (F : E593TripleSystem W) : Prop :=
  ∀ e : ↥F.edges, ∃ v ∈ e.val,
    (E593Levi F).IsBridge s(Sum.inl v, Sum.inr e)

def E593BergeCycle {W : Type u} (F : E593TripleSystem W) (m : ℕ) : Prop :=
  2 ≤ m ∧ ∃ (points : Fin m ↪ W) (edges : Fin m ↪ ↥F.edges),
    ∀ i j : Fin m, j.val = (i.val + 1) % m →
      points i ∈ (edges i).val ∧ points j ∈ (edges i).val

/-- The original classification with the explicit criterion in Li's Theorem 5.7. -/
def wishpool_target_prop : Prop :=
  ∀ (W : Type) [Finite W] (F : E593TripleSystem W),
    E593Obligatory.{u} F ↔
      E593Linear F ∧ E593EachEdgeMeetsBridge F ∧
        ∀ m : ℕ, E593BergeCycle F m → Even m
