module
public import DCH.Unified.Merger.DisjointCoreCreate.Merge
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

namespace Sweep

def spans (h : Heap) (xs ys : List Loc) := wire 9 (wire 9 h xs) ys

structure At (s : Mem) (h : Heap) (xs ys : List Loc) : Prop where
  heap : s.heap = spans h xs ys
  input : s.reg 2 = first xs
  stack : s.reg 1 = first ys
  nil : s.reg 8 = .nil
  lt : s.reg 7 = value .lt

structure Valid (h : Heap) (xs ys : List Loc) : Prop where
  ready : ∀ v ∈ xs ++ ys, Ready h v
  nd : (ids (xs ++ ys)).Nodup
  distinct : ∀ a ∈ xs ++ ys, ∀ b ∈ xs ++ ys, a.addr ≠ b.addr → cmp a.point b.point ≠ .eq

variable {s : Mem} {h : Heap} {xs ys : List Loc} {p q : Loc}

theorem At.size (a : At s h xs ys) : s.size = h.keys.card := by
  simp [Store.size,a.heap,spans]

theorem Valid.parts (ok : Valid h xs ys) :
    (ids xs).Nodup ∧ (ids ys).Nodup ∧ ∀ i ∈ ids xs, i ∉ ids ys := by
  have n := ok.nd
  rw [ids,List.map_append,List.nodup_append] at n
  exact ⟨n.1,n.2.1,fun i m n' => n.2.2 i m i n' rfl⟩

theorem Valid.move (ok : Valid h (p::xs) ys) : Valid h xs (p::ys) := by
  have perm : (xs ++ p::ys).Perm ((p::xs) ++ ys) := List.perm_middle
  exact ⟨fun _ m => ok.ready _ (perm.mem_iff.mp m),(perm.map Loc.addr).nodup_iff.mpr ok.nd,
    fun _ ma _ mb => ok.distinct _ (perm.mem_iff.mp ma) _ (perm.mem_iff.mp mb)⟩

theorem Valid.pop (ok : Valid h xs (q::ys)) : Valid h xs ys := by
  have sub : (xs ++ ys).Sublist (xs ++ q::ys) :=
    (List.sublist_cons_self q ys).append_left xs
  exact ⟨fun _ m => ok.ready _ (sub.subset m),ok.nd.sublist (sub.map _),
    fun _ ma _ mb => ok.distinct _ (sub.subset ma) _ (sub.subset mb)⟩

theorem Valid.left (ok : Valid h (p::xs) ys) :
    ∃ r, h.lookup p.addr = some r ∧ r 2 = .ptr p.cache ∧
      spans h (p::xs) ys = (spans h xs ys).insert p.addr (Function.update r 9 (first xs)) ∧
      spans h xs (p::ys) = (spans h xs ys).insert p.addr (Function.update r 9 (first ys)) := by
  obtain ⟨r,lk,pt,_⟩ := (ok.ready p List.mem_cons_self).row
  have x := (List.nodup_cons.mp ok.parts.1).1
  have y := ok.parts.2.2 _ List.mem_cons_self
  refine ⟨_,lk,pt,?_,?_⟩
  · rw [spans,wire_cons lk x,wire_insert y];rfl
  exact wire_cons ((outside (j:=9) x).trans lk) y

theorem Valid.right (ok : Valid h xs (q::ys)) :
    ∃ r, (spans h xs (q::ys)).lookup q.addr = some (Function.update r 9 (first ys)) ∧
      r 2 = .ptr q.cache ∧ r 9 = .nil ∧
      (spans h xs (q::ys)).insert q.addr r = spans h xs ys := by
  obtain ⟨r,lk,pt,n⟩ := (ok.ready q (List.mem_append_right _ List.mem_cons_self)).row
  have x : q.addr ∉ ids xs := fun m => ok.parts.2.2 _ m List.mem_cons_self
  have y := (List.nodup_cons.mp ok.parts.2.1).1
  have rd := (outside (j:=9) x).trans lk
  exact ⟨_,top_read rd y,pt,n,restore rd y⟩

theorem Valid.cache (ok : Valid h xs ys) (a : At s h xs ys) {v : Loc} (m : v ∈ xs ++ ys)
    {i : R} (reg : s.reg i = .ptr v.cache) : point s.heap (s.reg i) v.point := by
  have hv := ok.ready _ m
  have fr := hv.cache_out ok.ready
  rw [ids,List.map_append,List.mem_append,not_or] at fr
  apply hv.test reg
  rw [a.heap,spans,outside fr.2,outside fr.1]

end Sweep

end DCH.Unified.Merger.DisjointCoreCreate
