module

public import DCH.Splitter.ProbeQuery
public import DCH.Splitter.Build
public import DCH.Splitter.EndDelete
import Mathlib.Tactic

/-! A splitter candidate carries its leaf finger and its application label. A successful walk can split the existing balanced tree at that exact leaf. The path describes the parent links in the current tree. -/
@[expose] public section
namespace DCH.OracleArray.ProbeTree
open ProtectedSearch

variable {α : Type} {n : ℕ} {c d : ProtectedColoring n}


open FingerTree

structure Finger (α : Type) where
  path : Path α 0
  links : Marked path

def Backed (s : Slice α) (pointers : ℕ → Option (Finger α)) (credit : ℕ) :=
  ∀i (hi : i < s.size),∃f,pointers (i+1)=some f ∧ f.path.before.length=i ∧
    f.path.fill [s.get i hi]=s.items ∧ f.path.credit=credit

private theorem leaf {h : ℕ} (t : Tree α h) (p : Path α h) (i : ℕ) (hi : i < t.items.length) :
    ∃(x : α) (q : Path α 0),q.before.length=p.before.length+i ∧
      q.fill [x]=p.fill t.items ∧ q.credit=p.credit+t.credit := by
  induction h generalizing i with
  | zero =>
    have hz : i=0 := by change i<1 at hi;omega
    exact ⟨t,p,by rw [hz,Nat.add_zero],rfl,rfl⟩
  | succ h ih =>
    let child := FingerTree.pick t.val i hi
    have count : t.val.length=child.left.length+child.right.length+1 := by
      have len := congrArg List.length child.parts
      rw [List.length_append,List.length_cons] at len
      omega
    have small : 1≤child.left.length+child.right.length ∧
        child.left.length+child.right.length≤3 := by have := t.property;omega
    let parent := Path.up child.left child.right small p
    obtain ⟨x,q,rank,items,credit⟩ := ih child.node parent child.rank child.inside
    refine ⟨x,q,rank.trans ?_,items.trans ?_,credit.trans ?_⟩
    · simp only [parent,Path.before,List.length_append,Nat.add_assoc]
      exact congrArg (p.before.length+·) child.index.symm
    · change p.fill _=p.fill (t.val.flatMap Tree.items)
      apply congrArg p.fill
      have parts := congrArg (List.flatMap Tree.items) child.parts
      rw [parts,List.flatMap_append,List.flatMap_cons,List.append_assoc]
    · change parent.credit+child.node.credit=p.credit+(degreeCredit t.val.length+(t.val.map Tree.credit).sum)
      have parts := congrArg (List.map Tree.credit) child.parts
      rw [count,parts,List.map_append,List.map_cons,List.sum_append,List.sum_cons]
      simp only [parent,Path.credit]
      omega

/-- Existence of a common interpretation of all leaf fingers. This is a
representation theorem, separate from the cost of building the search tree. -/
theorem backed_cursor (s : Slice α) (cur : Cursor α) (same : cur.items=s.items) :
    ∃pointers,Backed s pointers cur.credit := by
  let root := cur.path.rebuildRoot cur.focus
  have items : root.val.tree.items=s.items := root.property.1.trans same
  have one (i : ℕ) (hi : i < s.size) :
      ∃f : Finger α, f.path.before.length=i ∧ f.path.fill [s.get i hi]=s.items ∧
        f.path.credit=cur.credit := by
    obtain ⟨x,p,rank,seq,credit⟩ := leaf root.val.tree .top i (by rwa [items,Slice.length_items])
    have pos : p.before.length=i := by simpa [Path.before] using rank
    have held : p.fill [x]=s.items := seq.trans items
    have value : x=s.get i hi := by
      rw [←s.atIndex i hi]
      rw [Path.fill_eq,List.append_assoc,List.singleton_append] at held
      simp only [←held,←pos]
      simp
    refine ⟨⟨p,mark p⟩,pos,by rw [←value]; exact held,?_⟩
    exact credit.trans ((Nat.zero_add _).trans root.property.2.1)
  classical
  choose finger spec using one
  let pointers : ℕ → Option (Finger α) := fun j =>
    if h : j-1 < s.size then some (finger (j-1) h) else none
  refine ⟨pointers,fun i hi => ⟨finger i hi,?_,spec i hi⟩⟩
  simp only [pointers,Nat.add_sub_cancel,dite_eq_left hi]

end DCH.OracleArray.ProbeTree
