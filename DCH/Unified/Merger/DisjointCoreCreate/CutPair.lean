module
public import DCH.Unified.Merger.DisjointCoreCreate.CutEmit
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

open SymbolicCreate
open TieBookWrapper (Split rightRead)
namespace Cuts

def pair : TieBookWrapper.Code := .seq 8 (find 0) (.seq 8 (rCopy 7 3) (find 1))

variable {f g : Heap} {vs : List Loc} {s : Mem} {c : SymShortcut} {cs : List SymShortcut}

theorem path_mono {h : Heap} (src : path f vs) (sub : HeapSub f h) : path h vs := by
  induction vs with
  | nil => trivial
  | cons v vs ih =>
    obtain ⟨⟨_,lk,n,z⟩,⟨_,rd,p⟩,tail⟩ := src
    exact ⟨⟨_,sub _ _ lk,n,z⟩,⟨_,sub _ _ rd,p⟩,ih tail⟩

theorem drop_path {xs : List Loc} (src : path f (xs++vs)) : path f vs := by
  induction xs with
  | nil => exact src
  | cons _ _ ih => exact ih src.2.2

theorem pair_runs {i a b : ℕ} {r : Row} (cur : s.reg 1 = .ptr i)
    (lk : f.lookup i = some r) (top : r 0 = .ptr a) (bot : r 1 = .ptr b)
    (p : TaggedPointRow f a c.left) (q : TaggedPointRow f b c.right)
    (part : Split s.heap g f) (src : path f vs) (head : s.reg 0 = first vs)
    (nd : (vs.map Loc.point).Nodup) (nil : s.reg 4 = .nil)
    (sub : ((c::cs).flatMap ends).Sublist (vs.map Loc.point)) :
    ∃ t l u ys, pair.Runs s t (26*(vs.length-ys.length)+13) s.size ∧
      t.heap = s.heap ∧ t.reg 0 = first ys ∧ t.reg 1 = s.reg 1 ∧ t.reg 2 = s.reg 2 ∧
      t.reg 4 = .nil ∧ t.reg 3 = .ptr l.cache ∧ t.reg 7 = .ptr u.cache ∧
      l ∈ vs ∧ u ∈ vs ∧ l.point = c.left ∧ u.point = c.right ∧ ys ⊆ vs ∧
      path f ys ∧ (ys.map Loc.point).Nodup ∧ (cs.flatMap ends).Sublist (ys.map Loc.point) ∧
      ys.length ≤ vs.length := by
  have ext : HeapSub f s.heap := by rw [part.eq];exact fun _ _ => rightRead part.sep
  have mono {j v} (z : TaggedPointRow f j v) : TaggedPointRow s.heap j v := by
    obtain ⟨_,rd,d⟩ := z;exact ⟨_,ext _ _ rd,d⟩
  obtain ⟨xs,l,zs,rfl,left,tail⟩ := decompose (p:=c.left) (rest:=c.right::cs.flatMap ends) sub
  obtain ⟨ys,u,ws,rfl,right,last⟩ := decompose tail
  have uniq := nd
  simp only [List.map_append,List.map_cons,List.nodup_append,List.nodup_cons] at uniq
  have follow := (show path f (l::(ys++u::ws)) from drop_path src).2.2
  obtain ⟨y,one,hp,keep,n,cache,po⟩ := find_runs cur (ext _ _ lk) top (path_mono src ext)
    head (by rw [left];exact mono p) nd nil
  let z := y.put 3 (y.reg 7)
  have ze : z.heap = s.heap := hp
  have preserve (j : Fin 16) (l : 1 ≤ j.val) (h : j.val ≤ 4) (ne : j ≠ 3) :
      z.reg j = s.reg j := (Function.update_of_ne ne ..).trans (keep j l h)
  obtain ⟨t,two,e,k,next_,end_,_⟩ := find_runs (s:=z)
    ((preserve 1 (by decide) (by decide) (by decide)).trans cur)
    (by rw [ze];exact ext _ _ lk) bot (show path z.heap (ys++u::ws) from po)
    (by simp +decide [z,Store.put,n]) (by rw [right,ze];exact mono q)
    (by simp only [List.map_append,List.map_cons,List.nodup_append,List.nodup_cons];exact uniq.2.1.2)
    ((preserve 4 (by decide) (by decide) (by decide)).trans nil)
  have sy : y.size = s.size := by rw [Store.size,hp];rfl
  have sz : z.size = s.size := sy
  refine ⟨t,l,u,ws,(Routine.seq_runs 8 one (Routine.seq_runs 8 (rCopy_runs y 7 3) two)).mono
    (by simp only [List.length_append,List.length_cons];omega) (by omega),e.trans hp,next_,?_,?_,?_,
    (k 3 (by decide) (by decide)).trans (by simp [z,Store.put,cache]),end_,
    by simp,by simp,left,right,?_,(drop_path follow).2.2,uniq.2.1.2.2.1.2,last,by simp;omega⟩
  · exact (k 1 (by decide) (by decide)).trans (preserve _ (by decide) (by decide) (by decide))
  · exact (k 2 (by decide) (by decide)).trans (preserve _ (by decide) (by decide) (by decide))
  · exact (k 4 (by decide) (by decide)).trans ((preserve _ (by decide) (by decide) (by decide)).trans nil)
  exact fun _ m => List.mem_append_right _ (.tail _ (List.mem_append_right _ (.tail _ m)))

end Cuts
end DCH.Unified.Merger.DisjointCoreCreate
