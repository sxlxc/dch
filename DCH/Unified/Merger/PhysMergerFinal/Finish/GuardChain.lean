module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.NormalizeSite
import Mathlib.Tactic

/-! Recover the ordered physical splitter items from a first pointer, including the middle packet of a joined splitter. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
namespace GuardLift
open PointerMachine HeapFrame DCH.Merger
open TieBookWrapper (Heap Row Split)
open FingerTree.Code.Flow FingerTree24 FingerTree24Mut Splitter Splitter.ClosedTree
open CertRefine hiding Program Mem Row
open SplitterFast
open scoped Classical
open CertRefine.Seed (Contains)
variable {xs ys zs : List Item} {p q : ℕ} {a g b f h : Rows}
  {es fs : Entries} {c : ProtectedColoring es.length} {w : Word} {v u : Regs}
set_option maxRecDepth 4096
set_option maxHeartbeats 600000


inductive Chain (h : Rows) : List Item → Prop
  | nil : Chain h []
  | cons {i : Item} {xs : List Item} {r : Record}
      (rd : h.lookup i.addr = some r) (key : r lowField = .scalar i.key)
      (pay : r payloadField = i.payload) (next : r nextField = firstPtr xs)
      (tail : Chain h xs) : Chain h (i :: xs)

theorem Chain.same (a : Chain h xs) (b : Chain h ys) (eq : firstPtr xs = firstPtr ys) : xs = ys := by
  induction a generalizing ys with
  | nil => cases b <;> first | rfl | contradiction
  | @cons i xs r rd key pay nxt _ ih =>
    cases b with
    | nil => contradiction
    | @cons j ys s row k p next rest =>
      have addr := Word.ptr.inj eq
      rw [←addr] at row
      cases Option.some.inj (rd.symm.trans row)
      have same := Word.scalar.inj (key.symm.trans k)
      have equal := pay.symm.trans p
      have head : i = j := by cases i; cases j; congr
      rw [head,ih rest (nxt.symm.trans next)]

theorem Chain.from_links
    (data : ∀ i ∈ xs, ∃ r, h.lookup i.addr = some r ∧ r lowField = .scalar i.key ∧
      r payloadField = i.payload)
    (links : ∀ k (ok : k < xs.length), ∃ r, h.lookup xs[k].addr = some r ∧
      r nextField = optPtr (xs[k+1]?.map Item.addr)) : Chain h xs := by
  induction xs with
  | nil => exact .nil
  | cons i ys ih =>
    obtain ⟨r,rd,key,pay⟩ := data i List.mem_cons_self
    obtain ⟨s,row,nxt⟩ := links 0 (by simp)
    cases Option.some.inj (rd.symm.trans row)
    refine .cons rd key pay (by simpa [firstPtr,List.head?_eq_getElem?] using nxt) ?_
    apply ih (fun j m => data j (.tail _ m))
    intro k ok
    obtain ⟨r,rd,nxt⟩ := links (k+1) (by simpa)
    exact ⟨r,rd,by simpa only [List.getElem?_cons_succ] using nxt⟩

theorem shape_chain (rep : OpenShape w xs p a) (inc : Contains a h) :
    Chain h xs ∧ (xs.map Item.addr).Nodup := by
  cases rep with
  | empty => exact ⟨.nil,by simp⟩
  | live tr =>
    obtain ⟨_,t,_,rfl,nd,_,_,stored,dll,_⟩ := tr
    refine ⟨Chain.from_links ?_ ?_,(List.nodup_append.mp nd).1⟩
    · intro i mi
      obtain ⟨_,r,rd,_,_,_,_,_,key,_,pay⟩ := t.item_stored_of_mem_inOrder stored i mi
      exact ⟨r,inc _ _ rd,key,pay⟩
    intro k ok
    obtain ⟨r,rd,_,nxt⟩ := dll k (by simpa)
    rw [List.getElem_map] at rd
    exact ⟨r,inc _ _ rd,by rw [List.getElem?_map] at nxt; exact nxt⟩

theorem packet_chain (pk : Packet f ys g) (inc : Contains g h) :
    Contains f h ∧ Chain h ys := by
  induction pk with
  | nil => exact ⟨inc,.nil⟩
  | @cons i xs a r _ fresh key pay next _ ih =>
    have inner : Contains a h := by
      intro j x eq
      have ne : j ≠ i.addr := fun same => fresh (same ▸ Finmap.mem_of_lookup_eq_some eq)
      exact inc _ _ (by rwa [Finmap.lookup_insert_of_ne _ ne])
    exact ⟨(ih inner).1,.cons (inc _ _ (Finmap.lookup_insert ..)) key pay next (ih inner).2⟩

end GuardLift
end DCH.Unified.Merger.PhysMergerFinal.Finish
