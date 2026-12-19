module

public import Std.Sat.CNF.Relabel
public import Std.Data.HashMap.Lemmas

@[expose] public section

namespace AndNet

open Std.Sat

/-- A proof-carrying table assigning distinct dense natural identifiers to
    existing Boolean circuit atoms. -/
structure Numbering (A : Type) [BEq A] [Hashable A] where
  table : Std.HashMap A Nat
  next : Nat
  bounded : ∀ (a : A) (id : Nat), table[a]? = some id → id < next
  different : ∀ (a b : A) (id : Nat), table[a]? = some id → table[b]? = some id → a = b

def Numbering.empty (A : Type) [BEq A] [Hashable A] : Numbering A :=
  ⟨∅, 0, by simp, by simp⟩

/-- A fresh key receives the current counter. Already assigned keys retain
    their old identifiers. -/
def Numbering.step [BEq A] [Hashable A] [LawfulBEq A] [LawfulHashable A]
    (numbering : Numbering A) (key : A) : Numbering A := by
  if found : numbering.table[key]? = none then
    refine ⟨numbering.table.insert key numbering.next, numbering.next + 1, ?_, ?_⟩
    · intro a id entry
      rw [Std.HashMap.getElem?_insert] at entry
      by_cases eq : key = a
      · subst a
        simp at entry
        omega
      · have old : numbering.table[a]? = some id := by simpa [eq] using entry
        have bound := numbering.bounded a id old
        omega
    · intro a b id entryA entryB
      rw [Std.HashMap.getElem?_insert] at entryA entryB
      by_cases eqA : key = a <;> by_cases eqB : key = b
      · exact eqA.symm.trans eqB
      · subst a
        simp [eqB] at entryA entryB
        have bound := numbering.bounded b id entryB
        omega
      · subst b
        simp [eqA] at entryA entryB
        have bound := numbering.bounded a id entryA
        omega
      · exact numbering.different a b id (by simpa [eqA] using entryA) (by simpa [eqB] using entryB)
  else exact numbering

theorem Numbering.step_has_key [BEq A] [Hashable A] [LawfulBEq A] [LawfulHashable A]
    (numbering : Numbering A) (key : A) : ∃ id, (numbering.step key).table[key]? = some id := by
  by_cases found : numbering.table[key]? = none
  · refine ⟨numbering.next, ?_⟩
    simp [Numbering.step, found]
  · cases h : numbering.table[key]? with
    | none => exact False.elim (found h)
    | some id => exact ⟨id, by simpa [Numbering.step, found] using h⟩

theorem Numbering.step_preserves [BEq A] [Hashable A] [LawfulBEq A] [LawfulHashable A]
    (numbering : Numbering A) (key a : A) (id : Nat)
    (old : numbering.table[a]? = some id) : (numbering.step key).table[a]? = some id := by
  by_cases found : numbering.table[key]? = none
  · have ne : key ≠ a := by
      intro same
      subst a
      rw [old] at found
      contradiction
    simpa [Numbering.step, found, Std.HashMap.getElem?_insert, ne] using old
  · simpa [Numbering.step, found] using old

def Numbering.addAll [BEq A] [Hashable A] [LawfulBEq A] [LawfulHashable A]
    (numbering : Numbering A) (keys : List A) : Numbering A := keys.foldl Numbering.step numbering

theorem Numbering.addAll_preserves [BEq A] [Hashable A] [LawfulBEq A] [LawfulHashable A]
    (numbering : Numbering A) (keys : List A) (key : A) (id : Nat)
    (old : numbering.table[key]? = some id) : (numbering.addAll keys).table[key]? = some id := by
  induction keys generalizing numbering with
  | nil => exact old
  | cons head tail ih => exact ih (numbering.step head) (Numbering.step_preserves numbering head key id old)

theorem Numbering.addAll_has_key [BEq A] [Hashable A] [LawfulBEq A] [LawfulHashable A]
    (numbering : Numbering A) (keys : List A) (key : A) (member : key ∈ keys) :
    ∃ id, (numbering.addAll keys).table[key]? = some id := by
  induction keys generalizing numbering with
  | nil => simp at member
  | cons head tail ih =>
    rcases List.mem_cons.mp member with eq | rest
    · subst head
      obtain ⟨id, entry⟩ := Numbering.step_has_key numbering key
      exact ⟨id, Numbering.addAll_preserves (numbering.step key) tail key id entry⟩
    · exact ih (numbering.step head) rest

/-- Enumerate all literal identifiers occurring in a formula. -/
def formulaAtoms (formula : CNF A) : List A :=
  formula.clauses.toList.flatMap (fun c => c.atoms.toList)

theorem formulaAtoms_mem (formula : CNF A) (a : A) : a ∈ formulaAtoms formula ↔ formula.VarMem a := by
  have clauseMem : ∀ c : CNF.Clause A, a ∈ c.atoms ↔ c.VarMem a := by
    intro c
    rw [CNF.Clause.VarMem_iff_exists_mem_literals, ← Array.mem_toList_iff, ← CNF.Clause.Internal.map_fst_literals]
    simp only [List.mem_map]
    constructor
    · rintro ⟨⟨_, sign⟩, member, rfl⟩
      exact ⟨sign, member⟩
    · rintro ⟨sign, member⟩
      exact ⟨(a, sign), member, rfl⟩
  simp [formulaAtoms, CNF.VarMem, clauseMem]

def formulaNumbering [BEq A] [Hashable A] [LawfulBEq A] [LawfulHashable A]
    (formula : CNF A) : Numbering A := (Numbering.empty A).addAll (formulaAtoms formula)

def numberFormula [BEq A] [Hashable A] [LawfulBEq A] [LawfulHashable A]
    (formula : CNF A) : CNF Nat :=
  let numbering := formulaNumbering formula
  formula.relabel (fun a => numbering.table[a]?.getD 0)

/-- Dense numbering of all used Boolean circuit atoms preserves satisfiability
    and therefore allows independently checked DIMACS refutations. -/
theorem numberFormula_unsat_iff [BEq A] [Hashable A] [LawfulBEq A] [LawfulHashable A]
    (formula : CNF A) : (numberFormula formula).Unsat ↔ formula.Unsat := by
  unfold numberFormula
  apply CNF.unsat_relabel_iff
  intro a b aMem bMem equal
  let numbering := formulaNumbering formula
  obtain ⟨idA, entryA⟩ := Numbering.addAll_has_key (Numbering.empty A) (formulaAtoms formula) a ((formulaAtoms_mem formula a).mpr aMem)
  obtain ⟨idB, entryB⟩ := Numbering.addAll_has_key (Numbering.empty A) (formulaAtoms formula) b ((formulaAtoms_mem formula b).mpr bMem)
  change numbering.table[a]?.getD 0 = numbering.table[b]?.getD 0 at equal
  change numbering.table[a]? = some idA at entryA
  change numbering.table[b]? = some idB at entryB
  rw [entryA, entryB] at equal
  have eq : idA = idB := equal
  exact numbering.different a b idA entryA (eq ▸ entryB)

#print axioms numberFormula_unsat_iff

end AndNet
