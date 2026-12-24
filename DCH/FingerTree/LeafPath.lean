module

public import DCH.FingerTree.BulkLayout
public import DCH.Splitter.TreeQuery
import Mathlib.Tactic

/-! Obtain every marked leaf path from a concrete balanced tree. A root-to-leaf
descent inspects child lengths and chooses the unique child covering the
requested rank. This supplies the ghost path/contents interpretation needed
when initializing a ranked splitter. -/

@[expose] public section
namespace DCH.FingerTree
variable {α : Type*} {h : ℕ}

structure Pick (cs : List (Tree α h)) (i : ℕ) where
  left : List (Tree α h)
  node : Tree α h
  right : List (Tree α h)
  rank : ℕ
  inside : rank < node.items.length
  parts : cs = left++node::right
  index : i = (left.flatMap Tree.items).length+rank

def pick (cs : List (Tree α h)) (i : ℕ) (hi : i < (cs.flatMap Tree.items).length) : Pick cs i :=
  match cs with
  | [] => False.elim (by simp at hi)
  | a::tail =>
    if yes : i < a.items.length then ⟨[],a,tail,i,yes,rfl,(Nat.zero_add _).symm⟩ else
      have htail : i-a.items.length < (tail.flatMap Tree.items).length := by
        simp only [List.flatMap_cons,List.length_append] at hi
        omega
      let s := pick tail (i-a.items.length) htail
      ⟨a::s.left,s.node,s.right,s.rank,s.inside,congrArg (a :: ·) s.parts,by
        simp only [List.flatMap_cons,List.length_append]
        have := s.index
        omega⟩

structure LeafAt (s : Tree α h) (out : Path α h) (i : ℕ) where
  leaf : α
  path : Path α 0
  items : path.fill [leaf] = out.fill s.items
  rank : path.before.length = out.before.length+i

def locateIn {h : ℕ} (s : Tree α h) (p : Path α h) (i : ℕ) (hi : i < s.items.length) : LeafAt s p i :=
  match h with
  | 0 => ⟨s,p,rfl,by
      have hz : i = 0 := by change i < 1 at hi; omega
      simp [hz]⟩
  | h+1 =>
    let q := pick s.val i hi
    have hlen : s.val.length = q.left.length+(q.right.length+1) := by
      simpa only [List.length_append,List.length_cons] using congrArg List.length q.parts
    have ha := s.property
    let path := Path.up q.left q.right (by omega) p
    let a := locateIn q.node path q.rank q.inside
    ⟨a.leaf,a.path,a.items.trans (by
        have := congrArg (List.flatMap Tree.items) q.parts
        simp only [List.flatMap_append,List.flatMap_cons] at this
        change p.fill _ = p.fill (s.val.flatMap Tree.items)
        apply congrArg p.fill
        simpa [List.append_assoc] using this.symm),
      a.rank.trans (by
        simp only [path,Path.before,List.length_append]
        have := q.index
        omega)⟩

end DCH.FingerTree
