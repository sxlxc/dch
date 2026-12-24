module
public import DCH.Unified.Merger.SpineCore.LocateLevel
public import DCH.Unified.Merger.SpineCore.OwnerLoop
public import DCH.Unified.Merger.DisjointCoreBack.Pipeline
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter DisjointCoreWindow SpineCore SpineCore.Init
open TieBookWrapper (Heap Row Split Name Mem Micro Code)
open MergerBands
open scoped Classical

open ArchivePath Extract

structure Slice (α : Type) where
  pre : List α
  mid : List α
  post : List α

def Slice.full {α} (w : Slice α) := w.pre ++ (w.mid ++ w.post)

variable {h : Heap} {j : Fin 10} {l m r a : List ℕ}

/-- Retarget only the last next-pointer of a prefix. -/
theorem appendWalk (old : Walk h j (l ++ a)) (tail : Walk h j r) (nd : (l ++ r).Nodup) :
    Walk (updField h l.getLast? j (front r)) j (l ++ r) := by
  induction l with
  | nil => simpa using tail
  | cons i l ih =>
    obtain ⟨⟨row,rd,e⟩,rest⟩ := old
    obtain ⟨off,n⟩ := List.nodup_cons.mp nd
    cases l with
    | nil =>
      exact ⟨⟨_,updField_lookup_self _ _ rd,Function.update_self ..⟩,
        tail.update _ (.inr fun k mk eq => off ((show k = i from (Option.some.inj eq).symm) ▸ mk))⟩
    | cons y ys =>
      have eq : (i::y::ys).getLast? = (y::ys).getLast? := by simp
      have ne : (y::ys).getLast? ≠ some i := fun e =>
        off (List.mem_append_left _ (List.mem_of_getLast? e))
      rw [eq]
      exact ⟨⟨_,(updField_lookup_ne _ _ ne).trans rd,e⟩,ih rest n⟩

def spliceDir (h : Heap) (j : Fin 10) (l m r : List ℕ) :=
  updField (updField h m.getLast? j (front r)) l.getLast? j (front (m ++ r))

theorem spliceWalk (old : Walk h j (l ++ r)) (fresh : Walk h j m) (nd : (l ++ (m ++ r)).Nodup) :
    Walk (spliceDir h j l m r) j (l ++ (m ++ r)) := by
  obtain ⟨_,mr,dis⟩ := List.nodup_append.mp nd
  apply appendWalk (a:=r) _ (appendWalk (a:=[]) (by simpa using fresh) (suffix_path old) mr) nd
  apply old.update
  refine .inr fun i mi e => ?_
  have hit := List.mem_of_getLast? e
  rcases List.mem_append.mp mi with hl|hr
  · exact dis _ hl _ (List.mem_append_left _ hit) rfl
  exact (List.nodup_append.mp mr).2.2 _ hit _ hr rfl

def splice (h : Heap) (l m r : List ℕ) :=
  spliceDir (spliceDir h 8 l m r) 7 r.reverse m.reverse l.reverse

theorem spliceLine (old : line h (l ++ r)) (fresh : line h m) (nd : (l ++ (m ++ r)).Nodup) :
    line (splice h l m r) (l ++ (m ++ r)) := by
  refine ⟨((spliceWalk old.1 fresh.1 nd).update _ (.inl (by decide))).update _ (.inl (by decide)),?_⟩
  have o := old.2
  have n := List.nodup_reverse.mpr nd
  simp only [List.reverse_append,List.append_assoc] at o n ⊢
  apply spliceWalk _ _ n
  · exact (o.update _ (.inl (by decide))).update _ (.inl (by decide))
  exact (fresh.2.update _ (.inl (by decide))).update _ (.inl (by decide))

theorem ofLine {x : Data} (p : line h (addresses x)) : SitesLinked x h := by
  intro l z r eq
  have a := p.1
  have b := p.2
  simp only [addresses,eq,List.map_append,List.map_cons,List.reverse_append,List.reverse_cons,
    List.append_assoc,List.singleton_append] at a b
  obtain ⟨_,lk,u⟩ := a.head
  obtain ⟨_,rd,v⟩ := b.head
  obtain rfl := Option.some.inj (lk.symm.trans rd)
  exact ⟨_,lk,by simpa [front] using v,by simpa [front] using u⟩

end DCH.Unified.Merger.SpineBack
