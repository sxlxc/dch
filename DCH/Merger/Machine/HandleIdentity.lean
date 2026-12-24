module

public import DCH.Merger.Machine.HandleAllocation
import Mathlib.Tactic

/-! Representation and base identity of freshly allocated two-source
handles. In particular, shared and distinct caller bases at one coordinate
use precisely the same program. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SharedHandle
open PointerMachine FingerTree.Code FingerTree.Code.Flow SourceSplice
open scoped Classical

def Backlinks (h : Storage) (handle : ℕ) (o : Owners) := ∀ d q, o.atSide d=some q →
  FingerTree.Code.read h q.addr 2=some (.ptr handle)

theorem backlink_hit {h : Storage} {handle : ℕ} {c : Cell} (live : c.addr∈h.keys) :
    FingerTree.Code.read (backlink h handle (some c)) c.addr 2=some (.ptr handle) := by
  simp [backlink,set_read live]

theorem backlink_retain {h : Storage} {handle addr : ℕ} {next : Option Cell}
    (live : ∀ q, next=some q → q.addr∈h.keys) (previous : FingerTree.Code.read h addr 2=some (.ptr handle)) :
    FingerTree.Code.read (backlink h handle next) addr 2=some (.ptr handle) := by
  cases next with
  | none => exact previous
  | some q =>
    by_cases eq : addr=q.addr
    · exact eq ▸ backlink_hit (live q rfl)
    · exact (read_set_other _ _ _ _ _ _ (.inl eq)).trans previous

theorem allocated_identity (m : Memory) {o : Owners} {c : Cell} {dir : ℕ} {p : Point}
    (rows : HasRows m.heap p o) (selected : o.left.or o.right=some c) :
    let n := made m c.base dir o
    Valid n.heap m.fresh p c.base o ∧ Backlinks n.heap m.fresh o ∧
      FingerTree.Code.read n.heap m.fresh 8=some (.ptr dir) ∧ FingerTree.Code.read n.heap m.fresh 2=some .nil := by
  let h := m.heap.insert m.fresh (handleRow c.base dir o)
  let l := backlink h m.fresh o.left
  let k := backlink l m.fresh o.right
  have ex : Extends m.heap h := Extends.insert _ _ _ m.fresh_absent
  have mem (d : Bool) (q : Cell) (cur : o.atSide d=some q) : q.addr∈m.heap.keys := by
    obtain ⟨_,lk,_⟩ := fetch (rows d q cur).2.1
    exact Finmap.mem_of_lookup_eq_some lk
  have apart (d : Bool) (v : Cell) (cur : o.atSide d=some v) : m.fresh≠v.addr :=
    fun eq => m.fresh_absent (eq ▸ mem d v cur)
  have afterLeft (f : Fin 9) : FingerTree.Code.read l m.fresh f=some (handleRow c.base dir o f) :=
    (backlink_other h m.fresh o.left _ f (.inl (apart false))).trans (by simp [h,FingerTree.Code.read])
  have hh (f : Fin 9) : FingerTree.Code.read k m.fresh f=some (handleRow c.base dir o f) :=
    (backlink_other l m.fresh o.right _ f (.inl (apart true))).trans (afterLeft f)
  have live_r (q : Cell) (cur : o.right=some q) : q.addr∈l.keys := by
    rw [show l.keys=h.keys from backlink_keys ..]
    exact ex.keys (mem true q cur)
  have cls (i : ℕ) (f : Fin 9) (ne : f≠2) : FingerTree.Code.read k i f=FingerTree.Code.read h i f :=
    (backlink_other l m.fresh o.right _ _ (.inr ne)).trans (backlink_other h m.fresh o.left _ _ (.inr ne))
  have rowsh : HasRows h p o := by
    intro d v cur
    obtain ⟨px,shell,bas⟩ := rows d v cur
    obtain ⟨r,lk,x,y⟩ := bas
    exact ⟨px,Extends.read ex shell,r,ex _ _ lk,x,y⟩
  have keep : HasRows k p o := hasRows_copy rowsh (fun _ _ _ => cls _ _ (by decide))
    (fun _ _ _ f hf => cls _ f (by rcases hf with rfl|rfl <;> decide))
  have own : o.owns c.base := by
    cases hl : o.left with
    | none => exact ⟨true,c,by simpa [Owners.atSide,hl] using selected,rfl⟩
    | some v =>
      obtain rfl : v=c := by simpa [hl] using selected
      exact ⟨false,v,hl,rfl⟩
  change Valid k m.fresh p c.base o ∧ Backlinks k m.fresh o ∧ FingerTree.Code.read k m.fresh 8=some (.ptr dir) ∧ FingerTree.Code.read k m.fresh 2=some .nil
  refine ⟨⟨⟨by simpa [handleRow,Function.update] using hh 0,fun b => ?_⟩,own,keep⟩,?_,
    by simpa [handleRow,Function.update] using hh 8,by simpa [handleRow,Function.update] using hh 2⟩
  · cases b with
    | false => simpa [side,handleRow,Function.update,Owners.atSide] using hh 3
    | true => simpa [side,handleRow,Function.update,Owners.atSide] using hh 4
  · intro d v cur
    cases d with
    | false =>
      have eq : o.left=some v := cur
      have got : FingerTree.Code.read l v.addr 2=some (.ptr m.fresh) := by
        change FingerTree.Code.read (backlink h m.fresh o.left) _ _=_
        rw [eq]; exact backlink_hit (ex.keys (mem false v cur))
      exact backlink_retain live_r got
    | true =>
      have eq : o.right=some v := cur
      change FingerTree.Code.read (backlink l m.fresh o.right) _ _=_
      rw [eq]; exact backlink_hit (live_r v eq)

end DCH.Merger.Physical.SharedHandle
