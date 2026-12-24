module
public import DCH.Unified.Merger.Splitter.FullQuery
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SplitterFast
open PointerMachine FingerTree.Code.Flow FingerTree24 FingerTree24Mut Splitter Splitter.ClosedTree
open CertRefine hiding Program Mem
open FingerTree24SplitJoin (Rep C_split)
open scoped Classical

/-- The open block needs only its two fingers, root and constant registers. -/
structure Ready (s : Mem) (xs : List Item) (phi : ℕ) (owned frame : Rows) : Prop where
  shape : OpenShape (s.reg 0) xs phi owned
  heap : s.heap = owned ∪ frame
  disj : owned.Disjoint frame
  left : s.reg 24 = firstPtr xs
  right : s.reg 25 = lastPtr xs
  null : s.reg 27 = .nil
  unit : s.reg 28 = .scalar 1

variable {s : Mem} {xs : List Item} {p : ℕ} {h f : Rows}

theorem Ready.card_le (a : Ready s xs p h f) :
    h.keys.card ≤ 2 * xs.length := by
  generalize hr : s.reg 0 = r at *
  have b := a.shape
  rw [hr] at b
  cases b with
  | empty => simp
  | live m => exact m.card_le

theorem Ready.size_le (a : Ready s xs p h f) :
    s.size ≤ f.keys.card + 2 * xs.length := by
  rw [Store.size,a.heap,rows_union_card a.disj]
  have := a.card_le
  omega

theorem Ready.tree (a : Ready s xs p h f) (ne : xs ≠ []) :
    ∃ r l u, s.reg 0 = .ptr r ∧ s.reg 24 = .ptr l ∧ s.reg 25 = .ptr u ∧
      Tree24Model r xs p h ∧ Tree24Rep r l u (xs.map fun i => (i.key,i.payload)) p h := by
  have b := a.shape
  generalize hr : s.reg 0 = w at b
  cases b with
  | empty => contradiction
  | live m =>
    refine ⟨_,_,_,rfl,?_,?_,m,m.toTree24Rep⟩
    · rw [a.left,firstPtr,List.head?_eq_some_head ne]; rfl
    · rw [a.right,lastPtr,List.getLast?_eq_getLast_of_ne_nil ne]; rfl

theorem Ready.sorted (a : Ready s xs p h f) :
    (xs.map Item.key).Pairwise (· < ·) := by
  by_cases ne : xs = []
  · simp [ne]
  obtain ⟨_,_,_,_,_,_,⟨_,_,_,_,_,sorted,_⟩,_⟩ := a.tree ne
  exact sorted

theorem Ready.lookup (a : Ready s xs p h f) {i : Item} (hi : i ∈ xs) :
    ∃ row, s.heap.lookup i.addr = some row ∧ row lowField = .scalar i.key ∧
      row payloadField = i.payload := by
  obtain ⟨_,_,_,_,_,_,⟨_,t,_,eq,_,_,_,stored,_⟩,_⟩ := a.tree (List.ne_nil_of_mem hi)
  obtain ⟨_,row,lk,_,_,_,_,_,key,_,pay⟩ :=
    t.item_stored_of_mem_inOrder stored i (eq.symm ▸ hi)
  rw [a.heap]
  exact ⟨row,lookup_union_owned lk,key,pay⟩

theorem Ready.links (a : Ready s xs p h f) :
    DLLAt s.heap (xs.map Item.addr) := by
  by_cases ne : xs = []
  · simp [ne,DLLAt]
  obtain ⟨_,_,_,_,_,_,⟨_,_,_,eq,_,_,_,_,dll,_⟩,_⟩ := a.tree ne
  rw [eq] at dll
  rw [a.heap]
  exact dll.congr (fun _ _ r lk => ⟨r,lookup_union_owned lk,rfl,rfl⟩)


theorem Ready.rep (a : Ready s xs p h f) :
    Rep (s.reg 0) (s.reg 24) (s.reg 25) (values xs) p h := by
  rw [a.left,a.right]
  simpa [FingerTree24SplitJoin.endWord,firstPtr,lastPtr,values,FingerTree24SplitJoin.entries]
    using (SplitterIO.model a.shape).toRep

theorem Ready.unique (a : Ready s xs p h f) : (xs.map Item.addr).Nodup := by
  by_cases e : xs = []
  · simp [e]
  obtain ⟨_,_,_,_,_,_,⟨_,t,_,eq,nd,_⟩,_⟩ := a.tree e
  rw [←eq]
  exact (List.nodup_append.mp nd).1
