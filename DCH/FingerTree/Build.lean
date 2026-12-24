module

public import DCH.FingerTree.Endpoint
import Mathlib.Tactic

/-! Bulk loading a leaf-oriented (2,4)-tree. A level with at least five
roots is packed into ceil(n/4) parents. The total parent/child slots read or
written over all levels is linear in the number of leaves. -/

@[expose] public section
namespace DCH.FingerTree
variable {α : Type*}

structure Root (α : Type*) where
  height : ℕ
  tree : Tree α height

def LoadResult {h} (ts : List (Tree α h)) := {r : Root α × ℕ //
  r.1.tree.items = ts.flatMap Tree.items ∧ r.2 ≤ 4*ts.length}

def loadStep {h} (ts : List (Tree α h)) (hn : ts ≠ [])
    (next : ∀ (ns : List (Tree α (h+1))), ns ≠ [] → ns.length < ts.length → LoadResult ns) :
    LoadResult ts :=
  if single : ts.length = 1 then
    let t := ts.head hn
    have he : ts = [t] := by cases ts with
                              | nil => contradiction
                              | cons a tail => simp at single; subst tail; rfl
    ⟨(⟨h,t⟩,1),by
      constructor
      · change t.items = ts.flatMap Tree.items
        have := congrArg (List.flatMap Tree.items) he
        simpa using this.symm
      · change 1 ≤ 4*ts.length
        omega⟩
  else if fits : ts.length ≤ 4 then
    let root := Tree.node ts ⟨by have := List.length_pos_iff.mpr hn; omega,fits⟩
    ⟨(⟨h+1,root⟩,ts.length+1),rfl,by
      change ts.length+1 ≤ 4*ts.length
      have := List.length_pos_iff.mpr hn
      omega⟩
  else
    let k := (ts.length+3)/4
    have hk : 2 ≤ k ∧ k < ts.length ∧ 2*k ≤ ts.length ∧ ts.length ≤ 4*k := by dsimp [k]; omega
    let ns := pack k ts hk.2.2.1 hk.2.2.2
    have nlen := ns.property.1
    have pos : ns.val ≠ [] := List.length_pos_iff.mp (by omega)
    let r := next ns.val pos (nlen.trans_lt hk.2.1)
    ⟨(r.val.1,r.val.2+ts.length+k+1),by
      refine ⟨r.property.1.trans ?_,?_⟩
      · rw [← forestItems,ns.property.2.1]
      · have hh := r.property.2
        change r.val.2 + ts.length + k + 1 ≤ 4*ts.length
        omega⟩

def load {h} (ts : List (Tree α h)) (hn : ts ≠ []) : LoadResult ts :=
  loadStep ts hn (fun ns hp _ => load ns hp)
termination_by ts.length

/-- Empty and singleton inputs are included. Bound counts aggregate numbers
of scanned child pointers, generated nodes and rounds. -/
def build (xs : List α) : {r : Option (Root α) × ℕ //
    r.1.elim [] (fun s => s.tree.items) = xs ∧ r.2 ≤ 4*xs.length+1} :=
  if empty : xs = [] then ⟨(none,1),by simp [empty]⟩ else
    let leaves : List (Tree α 0) := xs
    let r := load leaves empty
    ⟨(some r.val.1,r.val.2),by
      refine ⟨r.property.1.trans ?_,?_⟩
      · exact List.flatMap_singleton' xs
      · have hp := r.property.2
        exact hp.trans (Nat.le_add_right _ _)⟩

end DCH.FingerTree
