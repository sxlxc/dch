module

public import DCH.Unified.Merger.GuardWindowBridge.Collect
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.GuardWindowBridge
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands GuardWindow
open FingerTree24Mut (Step)
open scoped Classical

namespace Removal
variable {s : Mem} {a : Damage} {x : Site} {xs : List Site} {p z : Word}
    {es : List Entry} {g h : Rows 10}

def Path (a : Damage) (h : Rows 10) (p z : Word) : List Site → Prop
  | [] => True
  | x::xs => Word.ptr x.addr ≠ z ∧ Stored a h p x (first z xs) ∧ Path a h p z xs

theorem Path.move (path : Path a h p z xs)
    (same : ∀ i ∈ xs.flatMap block, g.lookup i = h.lookup i) : Path a g p z xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨ne,⟨r,lk,nxt,row⟩,tail⟩ := path
    rw [List.flatMap_cons] at same
    have eq (i) (m : i ∈ block x) := same i (List.mem_append_left _ m)
    refine ⟨ne,⟨r,(eq _ List.mem_cons_self).trans lk,nxt,?_⟩,
      ih tail (fun _ m => same _ (List.mem_append_right _ m))⟩
    cases e : x.owner with
    | none => rw [e] at row;exact row
    | some b =>
      rw [e] at row
      obtain ⟨v,own,k,l,rgt,inc,lost,one,two,raw⟩ := row
      refine ⟨v,own,(eq _ (by simp [block,e])).trans k,l,rgt,inc,lost,one,two,?_⟩
      intro f m
      obtain ⟨u,d,rd,rest⟩ := raw f m
      have hit : f.row ∈ ids b.entries := List.mem_map_of_mem m
      exact ⟨u,d,(eq _ (by simp [block,e,hit])).trans rd,rest⟩

def picked (a : Damage) (xs : List Site) := xs.reverse.filterMap (pick a)
def tape (a : Damage) (xs : List Site) := (picked a xs).flatMap Bridge.entries
def loop : CertRefine.Program := repeatWhileNeq 0 10 8 (body.toRoutine 8)

theorem runs (path : Path a s.heap (s.reg 11) z xs)
    (nd : (xs.flatMap block ++ ids es).Nodup)
    (cur : s.reg 0 = first z xs) (stop : s.reg 10 = z) (nil : s.reg 8 = .nil)
    (ls : Saved.Listing s.heap (s.reg 6) es) :
    ∃ t, loop.Runs s t (38*xs.length+1) s.size ∧
      t.heap.keys = s.heap.keys \ ((picked a xs).map Bridge.addr).toFinset ∧
      (∀ i ∉ xs.flatMap block, t.heap.lookup i = s.heap.lookup i) ∧
      Saved.Listing t.heap (t.reg 6) (tape a xs ++ es) ∧ (ids (tape a xs ++ es)).Nodup := by
  induction xs generalizing s es with
  | nil => exact ⟨s,whileNeq_done (cur.trans stop.symm),by simp [picked],fun _ _ => rfl,ls,nd⟩
  | cons x xs ih =>
    obtain ⟨ne,row,tail⟩ := path
    rw [List.flatMap_cons] at nd
    have mid := ((List.perm_append_comm (l₁:=block x) (l₂:=xs.flatMap block)).append_right
      (ids es)).nodup_iff.mp nd
    rw [List.append_assoc] at mid
    obtain ⟨_,one,sep⟩ := List.nodup_append.mp mid
    obtain ⟨u,go,next,keep,keys,same,more⟩ := step row cur nil ls one
    have tail' : Path a u.heap (u.reg 11) z xs := by
      rw [keep 11 (by decide)]
      exact tail.move fun i m => same i (fun k => sep i m _ (List.mem_append_left _ k) rfl)
    have sub : List.Sublist (ids (emitted a x ++ es)) (block x ++ ids es) := by
      rw [ids,List.map_append]
      exact (List.sublist_append_right _ _ |>.trans (footprint a x)).append_right _
    obtain ⟨t,run,eq,out,stored,uniq⟩ := ih tail' (mid.sublist (sub.append_left _))
      next ((keep 10 (by decide)).trans stop) ((keep 8 (by decide)).trans nil) more
    have neq : s.reg 0 ≠ s.reg 10 := by rw [cur,stop];exact ne
    have le := go.output_size
    have cons : picked a (x::xs) = picked a xs ++ (pick a x).toList := by
      simp [picked];rw [List.filterMap_cons];cases pick a x <;> rfl
    refine ⟨t,(whileNeq_step neq go run).mono (by rw [List.length_cons];omega) (by omega),
      ?_,?_,?_,?_⟩
    · rw [eq,keys,cons]
      ext i
      simp [shells];tauto
    · intro i m
      simp only [List.flatMap_cons,List.mem_append,not_or] at m
      rw [out _ m.2,same _ m.1]
    · rw [tape,cons,List.flatMap_append,List.append_assoc];exact stored
    rw [tape,cons,List.flatMap_append,List.append_assoc];exact uniq

end Removal

end DCH.Unified.Merger.GuardWindowBridge
