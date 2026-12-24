module
public import DCH.Unified.Merger.DisjointCoreCreate.KeyRead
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

namespace Payload
open SymbolicCreate (HeapSub)

inductive Path (h : Heap) (stop : Word) : Word → List Loc → Prop
  | nil : Path h stop stop []
  | snoc {w vs v} (tail : Path h stop w vs) (src : Source h v w)
      (live : Word.ptr v.addr ≠ stop) : Path h stop (.ptr v.addr) (vs++[v])

def last (vs : List Loc) := optPtr ((vs.map Loc.addr).getLast?)

variable {h k : Heap} {stop w : Word} {vs xs ys : List Loc} {v : Loc} {x : Data} {b : Bool}

theorem Source.mono (a : Source h v w) (inc : HeapSub h k) : Source k v w := by
  obtain ⟨⟨r,lk,l,n⟩,c⟩ := a
  exact ⟨⟨r,inc _ _ lk,l,n⟩,inc _ _ c⟩

theorem Path.mono (a : Path h stop w vs) (inc : HeapSub h k) : Path k stop w vs := by
  induction a with
  | nil => exact .nil
  | snoc _ src live ih => exact .snoc ih (src.mono inc) live

theorem source_at (lane_ : Lane x h b) (e : x.lane b = xs++v::ys) :
    Source h v (last xs) := by
  have len : xs.length < (x.lane b).length := by simp [e]
  have at_ : (x.lane b)[xs.length] = v := by simp [e]
  have pr : prev ((x.lane b).map Loc.addr) xs.length = last xs := by
    rw [e,List.map_append,prev,last,List.take_left' (by simp)]
  obtain ⟨_,_,c,_,_,_,lk⟩ := lane_.cells _ len
  rw [at_] at c lk
  exact ⟨⟨_,lk,rfl,pr⟩,c⟩

theorem path_at (p : Assembled x h) (e : x.lane b = xs++vs++ys) :
    Path h (last xs) (last (xs++vs)) vs := by
  induction vs using List.reverseRecOn generalizing ys with
  | nil => rw [List.append_nil];exact .nil
  | append_singleton vs v ih =>
    have eq : x.lane b = (xs++vs)++v::ys := by simp [e]
    have src := source_at (p.lanes b) eq
    have sub : (x.lane b).Sublist x.all := by
      cases b
      · exact List.sublist_append_left ..
      exact List.sublist_append_right ..
    have nd := (sub.map Loc.addr).nodup (Relabel.apart p).1
    rw [eq,List.map_append,List.map_cons,List.nodup_append] at nd
    have stop : Word.ptr v.addr ≠ last xs := by
      intro bad
      have m := List.mem_of_getLast? (opt_eq bad.symm)
      exact nd.2.2 _ (by rw [List.map_append];exact List.mem_append_left _ m)
        _ List.mem_cons_self rfl
    have end_ : last (xs++(vs++[v])) = .ptr v.addr := by simp [last,optPtr]
    rw [end_]
    exact .snoc (ih eq) src stop

end Payload
end DCH.Unified.Merger.DisjointCoreCreate
