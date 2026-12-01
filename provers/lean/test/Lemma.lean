import Lean
open Lean

/-- Mathlib's `lemma`, which a server has to treat as a theorem. -/
syntax (name := lemma) declModifiers group("lemma " declId ppIndent(declSig) declVal) : command

@[macro «lemma»] def expandLemma : Macro := fun stx =>
  let stx := stx.modifyArg 1 fun stx =>
    let stx := stx.modifyArg 0 (mkAtomFrom · "theorem" (canonical := true))
    stx.setKind ``Parser.Command.theorem
  pure <| stx.setKind ``Parser.Command.declaration

lemma as_lemma (n : Nat) : n + 0 = n := by
  have unused : n = n := rfl
  simp

/-- A lemma list without brackets, like Mathlib's `nontriviality α using a, b`. -/
syntax "simp_using " Parser.Tactic.simpArg,+ : tactic
macro_rules | `(tactic| simp_using $args,*) => `(tactic| simp only [$args,*])

theorem bracketless (n : Nat) : n + 0 + 0 = n := by
  simp_using Nat.add_zero, Nat.zero_add

theorem empties (n : Nat) : n + 0 = n := by
  simp [Nat.mul_comm, Nat.mul_assoc]
