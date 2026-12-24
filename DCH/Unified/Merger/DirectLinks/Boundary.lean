module

public import DCH.Unified.Merger.DirectLinks.Facts
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DirectLinks
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp PhysMergerImpl
open FingerTree24Mut (Step)
open scoped Classical

open Splice
variable {d : Directory} {I : Inputs} {dir : ℕ} {loc : LocatorTable} {side : Bool}
    {s : State} {h g rest live : Rows 10} {xs ys : List Site} {ls rs : List ℕ}
    {root : ℕ} {a : Site} {c : Cut} {cs : List Cell} {pkt : Word}

theorem boundary (v : View d dir I loc side h root xs ys) (legal : I.Legal) (ma : a ∈ xs)
    (keep : Keeps h rest root xs ys) (w : Window h (loc.locate a.point) root pkt a ls rs s)
    (ret : Retired rest g root (loc.locate a.point) side xs ys a (d.base a.point)
      (a.point ∈ I.side (!side)) c (s.extra (R:=16) (K:=64)))
    (inc : Seed.Contains (c.after g cs) live) (sub : Seed.Contains live s.heap)
    (surv : ∀ b ∈ xs ++ ys, b.point ≠ a.point → b.addr ∈ live.keys) :
    c.old 1 = s.reg 22 ∧ Back.Incoming s side (first cs (s.reg 22)) ∧
      Inside live (s.reg 22) ∧ Other s live h (a.point ∈ I.side (!side)) := by
  have read {x} (z : Slot rest root side xs a x) : h.lookup a.addr = some x.old :=
    (keep _ (.inr (Merge.in_addresses a (List.mem_append_left _ ma)).1)).symm.trans
      (z.addr ▸ z.stored.victim)
  have pin {x} (z : Slot rest root side xs a x) (field : c.field = x.field)
      (parent : c.parent = x.parent) (succ : c.old 1 = x.old 1) :
      c.old 1 = s.reg 22 ∧ Back.Incoming s side (first cs (s.reg 22)) := by
    have eq := w.nextNode.trans (at_read (read z) 1)
    refine ⟨succ.trans eq.symm,root,c.parent,_,w.core,?_,
      sub _ _ (inc _ _ (Finmap.lookup_insert _)),?_⟩
    · rw [parent,w.prevNode,at_read (read z),z.prior]
    rw [parent,← z.field,← field,Function.update_self,succ,eq]
  have next : Inside live (s.reg 22) := by
    rw [w.nextNode]
    exact v.after legal ma (fun _ m => surv _ (List.mem_append_left _ m))
  rcases ret with ⟨gone,_,x,_,nil⟩|⟨shared,b,u,y,x,otherSlot,readyPair,ready,parent,ptr,pr,node,owner⟩
  · obtain ⟨e,r⟩ := pin x rfl rfl rfl
    exact ⟨e,r,next,.inl ⟨gone,w.twin.trans ((at_read (read x) _).trans nil)⟩⟩
  obtain ⟨e,r⟩ := pin x ready.field parent ready.successor
  have twin := (at_read (read x) 4).trans ptr
  have tag := w.twin.trans twin
  obtain ⟨row,lk,n,_⟩ := (ready.opposite cs).2
  refine ⟨e,r,next,.inr ⟨shared,by simp [tag],_,_,w.shell,inc _ _ lk,?_⟩⟩
  rcases (v.x.2 a ma).1 with ⟨no,_⟩ | ⟨z,m,eq,k⟩
  · rw [twin] at no;contradiction
  have id := Word.ptr.inj (k.symm.trans twin)
  have rd : h.lookup y.victim = some y.old := by
    have hit := (Merge.in_addresses z (List.mem_append_right xs m)).1
    rw [id] at hit
    exact (keep _ (.inr hit)).symm.trans readyPair.other.victim
  refine ⟨?_,?_,_,tag,?_,?_,?_⟩
  · rw [n,← at_read rd,← id]
    exact v.flip.after legal m (fun _ u ne => surv _ (List.mem_append_right _ u)
      (fun x => ne (x.trans eq.symm)))
  · rw [show s.reg 30 = y.old 3 from pr,show y.old 3 = prev root y.parent from by
      exact otherSlot.prior,prev]
    split
    · exact .inl rfl
    obtain ⟨_,l,_⟩ := (ready.opposite cs).1
    exact .inr ⟨_,Finmap.mem_of_lookup_eq_some (inc _ _ l),rfl⟩
  · rw [at_read rd];exact pr
  · rw [at_read rd];exact node
  rw [at_read rd];exact owner

end DCH.Unified.Merger.DirectLinks
