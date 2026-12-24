module

public import DCH.FingerTree.LeafPath
import Mathlib.Tactic

/-! Instantiate the level-linked layout, the extreme fingers, and all payload
paths for every nonempty input sequence. -/

@[expose] public section
namespace DCH.SplitterTree
open FingerTree
variable {β : Type*}

def bulkLeaf {n : ℕ} (i : Fin n) : Bulk.Address n :=
  ⟨0,Nat.zero_le _,⟨i.val,by simp [Bulk.count]⟩⟩

def bulkEnds (n : ℕ) (hn : 0 < n) : Links.Fingers (Bulk.Address n) :=
  ⟨bulkLeaf ⟨0,hn⟩,bulkLeaf ⟨0,hn⟩,bulkLeaf ⟨n-1,by omega⟩⟩

theorem bulkAligned (n : ℕ) (hn : 0 < n) :
    Links.Aligned (Bulk.links n) (Bulk.layout n hn) (bulkEnds n hn) 0 0 := by
  have ht := (Bulk.layout n hn).leafWidth (bulkLeaf ⟨n-1,by omega⟩) rfl
  have hf := (Bulk.layout n hn).leafWidth (bulkLeaf ⟨0,hn⟩) rfl
  have zero : (bulkLeaf ⟨0,hn⟩).start = 0 := by simp [bulkLeaf,Bulk.Address.start]
  have last : (bulkLeaf (n := n) ⟨n-1,by omega⟩).start = n-1 := by simp [bulkLeaf,Bulk.Address.start]
  change (bulkLeaf (n := n) ⟨n-1,_⟩).stop = (bulkLeaf (n := n) ⟨n-1,_⟩).start+1 at ht
  change (bulkLeaf ⟨0,hn⟩).stop = (bulkLeaf ⟨0,hn⟩).start+1 at hf
  refine ⟨?_,?_,?_,rfl,rfl,rfl⟩
  · exact ⟨zero.le,by change 0 < (bulkLeaf ⟨0,hn⟩).stop; omega⟩
  · exact ⟨last.le,by change n-1 < (bulkLeaf (n := n) ⟨n-1,_⟩).stop; omega⟩
  · exact ⟨zero.le,by change 0 < (bulkLeaf ⟨0,hn⟩).stop; omega⟩

def rootOf (xs : List β) (nonempty : xs ≠ []) : {r : Root β // r.tree.items = xs} :=
  let leaves : List (Tree β 0) := xs
  let r := load leaves nonempty
  ⟨r.val.1,r.property.1.trans (List.flatMap_singleton' xs)⟩

def buildLeaves (xs : List β) (hn : xs ≠ []) :
    LiveLeaves (Bulk.links xs.length) (Bulk.layout xs.length (List.length_pos_iff.mpr hn)) xs := by
  let n := xs.length
  let pos := List.length_pos_iff.mpr hn
  let r := rootOf xs hn
  let leaf (u : Bulk.Address n) := locateIn r.val.tree .top u.start (by
    rw [r.property]; exact u.ends.1.trans_le u.ends.2)
  refine ⟨rfl,fun _ => rfl,?_,bulkEnds n pos,bulkAligned n pos,fun u _ => (leaf u).leaf,
    fun u _ => (leaf u).path,fun u _ => mark (leaf u).path,?_,?_⟩
  · intro u
    change u.stop-1+1 = u.stop
    have := u.ends.1
    omega
  · intro u _
    change (leaf u).path.before.length = u.start
    simpa [Path.before] using (leaf u).rank
  · intro u _
    exact (leaf u).items.trans r.property

/-- Complete executable entry point. Subsequent queries use the returned
state, so every suspension keeps the active layout and search position. -/
def buildClosed (xs : List β) (h : xs ≠ []) : Closed (buildLeaves xs h) := close _

end DCH.SplitterTree
