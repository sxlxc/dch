module
public import DCH.Unified.Merger.DisjointCoreWindow.EndpointSurvival
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace CutList

open SymbolicApply

def word (c : Choice) := optPtr (c.map Prod.fst)

def dropSame (c d : Choice) : Choice := if word c = word d then none else c

def third (l m r : Choice) := dropSame (dropSame r m) (dropSame l m)

def choices (l m r : Choice) := (dropSame l m).toList ++ m.toList ++ (third l m r).toList

variable {l m r : Choice} {i : ℕ} {k : SymShortcut} {x : Data} {b : Bool}
  {h : Heap} {root : ℕ} {lo p hi : Loc}

theorem word_some {c : Choice} : word c = .ptr i ↔ ∃ s, c = some (i,s) := by
  rcases c with _|⟨a,s⟩ <;> simp [word,optPtr]

theorem drop_iff {a d : Choice} : dropSame a d = some (i,k) ↔
    a = some (i,k) ∧ word d ≠ .ptr i := by
  by_cases eq : a = some (i,k)
  · subst a
    unfold dropSame
    split <;> simp_all [word,optPtr,eq_comm]
  simp [dropSame,eq]

theorem addr_in {a : Choice} : i ∈ a.toList.map Prod.fst ↔ word a = .ptr i := by
  rcases a with _|⟨j,s⟩ <;> simp [word,optPtr,eq_comm]

theorem drop_addr {a d : Choice} :
    word (dropSame a d) = .ptr i ↔ word a = .ptr i ∧ word d ≠ .ptr i := by
  rw [word_some,word_some]
  simp only [drop_iff,exists_and_right]

theorem choices_distinct (l m r : Choice) : ((choices l m r).map Prod.fst).Nodup := by
  have nd (c : Choice) : (c.toList.map Prod.fst).Nodup := by cases c <;> simp
  simp only [choices,third,List.map_append,List.nodup_append,nd,true_and,List.mem_append,
    addr_in,ne_eq,drop_addr]
  grind

theorem small (l m r : Choice) : (choices l m r).length ≤ 3 := by
  have len (c : Choice) : c.toList.length ≤ 1 := by cases c <;> simp
  rw [choices,List.length_append,List.length_append]
  have := len (dropSame l m)
  have := len m
  have := len (third l m r)
  omega

def choiceOf (x : Data) (v : Loc) : Choice := (linkedCut x v).map fun c => (c.addr,lineOf c)

theorem choice_mem (graph : Graph x root h) {v : Loc} (pos : v ∈ x.lane b)
    (eq : choiceOf x v = some (i,k)) : ∃ c ∈ x.cuts b, (i,k) = (c.addr,lineOf c) := by
  obtain ⟨c,e,q⟩ := Option.map_eq_some_iff.mp eq
  exact ⟨c,by rw [← lane_side graph pos];exact List.mem_of_find?_eq_some e,q.symm⟩

theorem covers_address (l m r : Choice) :
    i ∈ (choices l m r).map Prod.fst ↔ word l = .ptr i ∨ word m = .ptr i ∨ word r = .ptr i := by
  simp only [choices,third,List.map_append,List.mem_append,addr_in,ne_eq,drop_addr]
  tauto

theorem choice_word (graph : Graph x root h) {v : Loc} (pos : v ∈ x.all) :
    word (choiceOf x v) = optPtr v.shortcut := by
  cases e : v.shortcut with
  | none =>
    have eq : linkedCut x v = none := List.find?_eq_none.mpr (by simp [e])
    simp [choiceOf,eq,word]
  | some i =>
    obtain ⟨c,m,rfl⟩ := List.mem_map.mp (graph.shortcut _ pos _ e)
    have eq : linkedCut x v = some c := (linked_iff graph m).mpr e
    simp [choiceOf,eq,word]

theorem original {a : ℕ × SymShortcut} (hit : a ∈ choices l m r) :
    l = some a ∨ m = some a ∨ r = some a := by
  obtain ⟨i,k⟩ := a
  simp only [choices,third,List.mem_append,Option.mem_toList,drop_iff] at hit
  tauto

end CutList
end DCH.Unified.Merger.DisjointCoreWindow
