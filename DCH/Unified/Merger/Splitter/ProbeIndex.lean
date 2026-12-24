module
public import DCH.Unified.Merger.Splitter.ProbeClosed
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.Splitter
open PointerMachine FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut
open scoped Classical

open OracleArray.ProbeTree

namespace Scan

/-- The read-only decision rows have their own retirement chain in field 9.
The chain head is independent of the continuation and survives a pause. -/
inductive Index (base : Rows) : Word → ℕ → Rows → Prop
  | nil : Index base .nil 0 base
  | cons {h p n a} {r : Record} (rest : Index base p n h) (fresh : a ∉ h)
      (link : r 9 = p) : Index base (.ptr a) (n+1) (h.insert a r)

def Extends (h g : Rows) := ∀ a r, h.lookup a = some r → g.lookup a = some r

variable {h g base : Rows} {p : Word} {n : ℕ} {valid : Word → Prop}

theorem Extends.trans {f : Rows} (a : Extends h g) (b : Extends g f) : Extends h f :=
  fun i r k => b i r (a i r k)

theorem Extends.alloc {a : ℕ} {r : Record} (fresh : a ∉ h) : Extends h (h.insert a r) := by
  intro i row lk
  have ne : i ≠ a := fun e => fresh (e ▸ Finmap.mem_of_lookup_eq_some lk)
  rw [Finmap.lookup_insert_of_ne _ ne];exact lk

theorem Cell.lift {pair l r b} (x : Cell h valid p pair l r b)
    (e : Extends h g) : Cell g valid p pair l r b := by
  obtain ⟨a,row,eq,lk,fields⟩ := x.stored
  exact ⟨⟨a,row,eq,e _ _ lk,fields⟩,x.low,x.high⟩

theorem Linked.lift {node} (x : Linked h valid p node) (e : Extends h g) :
    Linked g valid p node := by
  induction x with
  | empty => exact .empty
  | turn row _ _ il ir => exact .turn (row.lift e) il ir
  | expand fst snd _ _ _ il im ir => exact .expand (fst.lift e) (snd.lift e) il im ir

theorem Index.card (a : Index base p n h) : h.keys.card = base.keys.card+n := by
  induction a with
  | nil => simp
  | cons _ fresh _ ih =>
    rw [keys_insert_card_of_notMem _ (fun m => fresh (Finmap.mem_keys.mp m)),ih];omega

theorem Index.extends (a : Index base p n h) : Extends base h := by
  induction a with
  | nil => exact fun _ _ k => k
  | cons _ fresh _ ih => exact ih.trans (Extends.alloc fresh)

def rowOf (pair : Word × Word) (l r b next : Word) : Record :=
  fun j => if j = 0 then pair.1 else if j = 1 then pair.2 else if j = 2 then l
    else if j = 3 then r else if j = 4 then b else next

def Supported (valid : Word → Prop) : Node Word → Prop
  | .empty => True
  | .turn x l r => valid x.1 ∧ valid x.2 ∧ Supported valid l ∧ Supported valid r
  | .expand x y l m r => valid x.1 ∧ valid x.2 ∧ valid y.1 ∧ valid y.2 ∧
      Supported valid l ∧ Supported valid m ∧ Supported valid r

private theorem storeCell (a : ℕ) (pair : Word × Word) (l r b next : Word)
    (x : valid pair.1) (y : valid pair.2) :
    Cell (h.insert a (rowOf pair l r b next)) valid (.ptr a) pair l r b :=
  ⟨⟨a,_,rfl,Finmap.lookup_insert _,rfl,rfl,rfl,rfl,rfl⟩,x,y⟩

/-- A concrete heap layout for an arbitrary decision tree. The continuation
and the retirement pointer need not coincide. -/
theorem pack {node : Node Word} (ok : Supported valid node) (a : Index base p n h) :
    ∃ g ptr head m, Index base head m g ∧ Extends h g ∧
      Linked g valid ptr node ∧ m ≤ n+2*node.cells := by
  induction node generalizing h p n with
  | empty => exact ⟨h,.nil,p,n,a,fun _ _ k => k,.empty,by omega⟩
  | turn pair l r il ir =>
    obtain ⟨x,y,ol,orr⟩ := ok
    obtain ⟨g,b,_,_,t,e,L,c⟩ := il ol a
    obtain ⟨u,d,hd,m,i,j,R,k⟩ := ir orr t
    let addr := u.keys.sup Nat.succ
    let row := rowOf pair b d (.ptr addr) hd
    have f : addr ∉ u := fresh_notMem_heap _
    have ex : Extends u (u.insert addr row) := Extends.alloc f
    exact ⟨_,_,_,_,Index.cons (r:=row) i f rfl,e.trans (j.trans ex),
      .turn (storeCell addr pair b d (.ptr addr) hd x y) (L.lift (j.trans ex)) (R.lift ex),
      by rw [Node.cells];omega⟩
  | expand low high l m r il im ir =>
    obtain ⟨x,y,x',y',ol,om,orr⟩ := ok
    obtain ⟨_,b,_,_,t,e,L,c⟩ := il ol a
    obtain ⟨_,d,_,_,u,j,M,k⟩ := im om t
    obtain ⟨v,z,hd,_,i,w,R,fee⟩ := ir orr u
    let addr := v.keys.sup Nat.succ
    let row := rowOf low b (.ptr (addr+1)) (.ptr addr) hd
    let row' := rowOf high d z (.ptr addr) (.ptr addr)
    have f : addr ∉ v := fresh_notMem_heap _
    have f' : addr+1 ∉ v.insert addr row := by
      intro mem
      rcases Finmap.mem_insert.mp mem with bad|bad
      · omega
      have le : (addr+1).succ ≤ addr := Finset.le_sup (f:=Nat.succ) (Finmap.mem_keys.mpr bad)
      omega
    have ex : Extends v (v.insert addr row) := Extends.alloc f
    have ex' : Extends (v.insert addr row) ((v.insert addr row).insert (addr+1) row') := Extends.alloc f'
    have all := ex.trans ex'
    have top := storeCell (h:=v) addr low b (.ptr (addr+1)) (.ptr addr) hd x y
    refine ⟨_,_,_,_,Index.cons (r:=row') (Index.cons (r:=row) i f rfl) f' rfl,
      e.trans (j.trans (w.trans all)),.expand (top.lift ex')
        (storeCell _ high d z (.ptr addr) (.ptr addr) x' y') (L.lift (j.trans (w.trans all)))
        (M.lift (w.trans all)) (R.lift all),?_⟩
    rw [Node.cells];omega

theorem support_layout (row : ℕ → Word) (lo stop stride : ℕ) :
    Supported (Set.range row) (layout row lo stop stride) := by
  rw [layout]
  split
  · split
    · exact ⟨⟨_,rfl⟩,⟨_,rfl⟩,support_layout ..,support_layout ..⟩
    · exact ⟨⟨_,rfl⟩,⟨_,rfl⟩,⟨_,rfl⟩,⟨_,rfl⟩,support_layout ..,support_layout ..,support_layout ..⟩
  · trivial
termination_by stop-lo
decreasing_by all_goals omega

theorem pack_state {c : ProtectedColoring n} (row : ℕ → Word) (st : OracleArray.State c) (base : Rows) :
    ∃ g ptr head m, Index base head m g ∧ Extends base g ∧
      Linked g (Set.range row) ptr (atState row st) ∧ g.keys.card ≤ base.keys.card+2*(n+1) := by
  have ok : Supported (Set.range row) (atState row st) := by
    cases st <;> exact support_layout ..
  obtain ⟨g,ptr,head,m,idx,e,link,le⟩ := pack ok (Index.nil (base:=base))
  have := linear row st
  exact ⟨g,ptr,head,m,idx,e,link,by rw [idx.card];omega⟩

def dropRow : Micro := .seqList [.read 28 9 29,.free 28,.copy 29 28]

def releaseIndexRoutine : Code := repeatWhileNeq 28 27 27 (dropRow.toRoutine 27)

theorem releaseIndexRoutine_runs {s : Mem} (idx : Index base p n h)
    (heap : s.heap = h) (head : s.reg 28 = p) (nil : s.reg 27 = .nil) :
    ∃ t, releaseIndexRoutine.Runs s t (7*n+1) s.size ∧ t.heap = base := by
  induction idx generalizing s with
  | nil => exact ⟨s,whileNeq_done (head.trans nil.symm),heap⟩
  | @cons g p n a r _ fresh link ih =>
    let u : Mem := ⟨Function.update (Function.update s.reg 29 p) 28 p,g⟩
    have erase : (g.insert a r).erase a = g := by
      apply Finmap.ext_lookup
      intro j
      by_cases eq : j = a
      · subst j;rw [Finmap.lookup_erase,Finmap.lookup_eq_none.mpr fresh]
      rw [Finmap.lookup_erase_ne eq,Finmap.lookup_insert_of_ne _ eq]
    have ex : dropRow.exec s = some u := by
      simp +decide [dropRow,Step.seqList,Step.exec,Store.put,head,heap,link,erase,u,Finmap.mem_insert]
    have run : (dropRow.toRoutine 27).Runs s u 5 s.size := (Step.sound _ _ ex).1
    obtain ⟨t,loop,out⟩ := ih (s:=u) rfl (by simp [u]) (by simp +decide [u,nil])
    have ne : s.reg 28 ≠ s.reg 27 := by simp [head,nil]
    have := run.output_size
    exact ⟨t,(whileNeq_step ne run loop).mono (by omega) (by omega),out⟩


theorem Index.frame {owned frame : Rows} (idx : Index base p n h)
    (heap : base = owned ∪ frame) (disj : owned.Disjoint frame) :
    ∃ g, h = owned ∪ g ∧ owned.Disjoint g ∧ Index frame p n g := by
  induction idx with
  | nil => exact ⟨frame,heap,disj,.nil⟩
  | @cons h p n a r _ fresh link ih =>
    obtain ⟨g,eq,away,tail⟩ := ih
    rw [eq] at fresh ⊢
    have no : a ∉ owned := fun m => fresh (Finmap.mem_union.mpr (.inl m))
    have ng : a ∉ g := fun m => fresh (Finmap.mem_union.mpr (.inr m))
    have nd : (g.insert a r).Disjoint owned :=
      rows_disjoint_insert_left (fun i x y => away i y x) no
    refine ⟨_,?_,fun i x y => nd i y x,.cons tail ng link⟩
    rw [Finmap.union_comm_of_disjoint away,Finmap.insert_union,Finmap.union_comm_of_disjoint nd]

/-- The layout witness is independent of every future oracle. Its retirement
returns exactly the original open heap, even after the cursor has moved. -/
theorem index_open {s : Mem} {xs : List FingerTree24Mut.Item} {phi : ℕ} {owned frame : Rows}
    (a : OpenTreeRep s xs phi owned frame) (ne : xs ≠ []) :
    ∃ u root g m,
      ClosedRep u xs (Set.range (leafAddr xs))
        (OracleArray.State.start (OracleArray.Slice.all xs.length)) root phi owned g ∧
      Index s.heap (u.reg 28) m u.heap ∧ m ≤ 2*(xs.length+1) ∧
      u.size ≤ frame.keys.card + 4*xs.length+2 := by
  obtain ⟨root,_,_,_,_,_,tree,_⟩ := a.tree ne
  obtain ⟨h,ptr,head,m,idx,_,linked,cap⟩ :=
    pack_state (leafAddr xs) (OracleArray.State.start (OracleArray.Slice.all xs.length)) s.heap
  obtain ⟨g,heap,disj,_⟩ := idx.frame a.heap a.disj
  let u : Mem := ⟨Function.update (Function.update s.reg 24 ptr) 28 head,h⟩
  have keep : u.reg 28 = head := by simp [u]
  have size := a.size_le
  change s.heap.keys.card ≤ _ at size
  have card := idx.card
  refine ⟨u,root,g,m,⟨tree,heap,disj,rfl,?_,?_,Replay.initial⟩,by rw [keep];exact idx,
    by omega,by change h.keys.card ≤ _;omega⟩
  · simp +decide [u,a.null]
  · simpa +decide [u] using linked

end Scan
end DCH.Unified.Merger.Splitter
