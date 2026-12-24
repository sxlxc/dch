module
public import DCH.Unified.Merger.TieBookWrapper.Create
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TieBookWrapper
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open scoped Classical

open Tie.Book (scope mem_scope)
variable {M : DisjointPaddedMerger} {d : Directory} {dir k r : ℕ} {I : Inputs}
  {s : Mem} {c b f : Heap} {m u : Name} {w l : Word} {H : Finset Point} {p : Point}

abbrev tailHeap (f : Heap) (dir r : ℕ) (w : Word) := f.insert dir (header r w)

structure Ready (M : DisjointPaddedMerger) (d : Directory) (dir : ℕ) (I : Inputs)
    (H : Finset Point) (k : ℕ) (m : Name) (p : Point) (l : Word) (s : Mem) (f : Heap) : Prop where
  parts : ∃ r u c b w, M.CoreRep d r I H u k c ∧ Book (values d I H u) (scope I) m b w ∧
    Split s.heap c (b ∪ tailHeap f dir r w) ∧ b.Disjoint (tailHeap f dir r w) ∧
    s.reg 9 = .ptr r ∧ s.reg 0 = .ptr (u p)
  packet : s.reg 1 = l
  pivot : s.reg 10 = .ptr (m p)
  root : s.reg 11 = .ptr dir
  backup : s.reg 12 = l
  fresh : dir ∉ f

theorem frameSize {v : Data} (bk : Book v (scope I) m b w) (bf : b.Disjoint (tailHeap f dir r w))
    (n : dir ∉ f) : (b ∪ tailHeap f dir r w).keys.card ≤ volume I + f.keys.card := by
  rw [rows_union_card bf,tailHeap,keys_insert_card_of_notMem _ n]
  have := bk.size
  unfold volume; omega

theorem growDir {S T : Finset Point} (a : DirStored10 d f S) (sub : T ⊆ S)
    (lift : ∀ i row, f.lookup i = some row → b.lookup i = some row) : DirStored10 d b T := by
  refine ⟨?_,fun _ m _ n => a.2 (sub m) (sub n)⟩
  intro q mq
  obtain ⟨z,h,x,y⟩ := a.1 q (sub mq)
  exact ⟨z,lift _ _ h,x,y⟩

theorem growPacket {xs : List Point} {ids : List ℕ} (a : Packet10 d f l xs ids)
    (lift : ∀ i row, f.lookup i = some row → b.lookup i = some row) : Packet10 d b l xs ids := by
  induction xs generalizing l ids with
  | nil => cases ids <;> exact a
  | cons q qs ih =>
    cases ids with
    | nil => contradiction
    | cons i ids =>
      obtain ⟨ptr,z,h,x,y⟩ := a
      exact ⟨ptr,z,lift _ _ h,x,ih y⟩

theorem growFrame (bf : b.Disjoint (tailHeap f dir r w)) (n : dir ∉ f) :
    ∀ i row, f.lookup i = some row → (b ∪ tailHeap f dir r w).lookup i = some row := by
  intro i row h
  have ne : i ≠ dir := fun e => n (e ▸ Finmap.mem_of_lookup_eq_some h)
  exact rightRead bf ((Finmap.lookup_insert_of_ne _ ne).trans h)

def enter (side : Bool) : Micro := .seqList [.copy 0 10,.copy 9 11,.copy 1 12,.read 9 0 9,
  .read 0 4 3,.read 0 1 0,.const (if side then 1 else 0) 2]

theorem enter_runs (core : M.CoreRep d r I H u k c)
    (bk : Book (values d I H u) (scope I) m b w) (mp : p ∈ I.visible)
    (x : Split s.heap c (b ∪ tailHeap f dir r w)) (bf : b.Disjoint (tailHeap f dir r w))
    (nf : dir ∉ f) (top : s.reg 9 = .ptr dir) (cur : s.reg 0 = .ptr (m p)) (side : Bool) :
    ∃ t, ((enter side).toRoutine 8).Runs s t 13 s.size ∧
      Ready M d dir I H k m p (s.reg 1) t f ∧ t.reg 2 = bit side ∧ t.reg 3 = bit (Tie.leader I H p) := by
  obtain ⟨n,a,l⟩ := bk.read (mem_scope.mpr mp)
  have rd := (x.swap bf).1.read l
  have hdr : s.heap.lookup dir = some (header r w) := by
    rw [x.eq];exact rightRead x.sep (rightRead bf (Finmap.lookup_insert _))
  let t := ((((((s.put 10 (s.reg 0)).put 11 (s.reg 9)).put 12 (s.reg 1)).put 9 (.ptr r)).put 3
    (bit (Tie.leader I H p))).put 0 (.ptr (u p))).put 2 (bit side)
  have ev : (enter side).exec s = some t := by
    simp +decide [enter,Step.seqList,Step.exec,top,cur,rd,hdr,Store.put,t]
    rfl
  refine ⟨t,(Step.sound _ _ ev).1,⟨⟨r,u,c,b,w,core,bk,x,?_,?_,?_⟩,?_,?_,?_,?_,nf⟩,?_,?_⟩
  all_goals first | exact bf | simp +decide [t,Store.put,cur,top]

end DCH.Unified.Merger.TieBookWrapper
