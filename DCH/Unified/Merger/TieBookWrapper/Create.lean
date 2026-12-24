module
public import DCH.Unified.Merger.TieBookWrapper.Finish
public import DCH.Unified.Merger.TieBookWrapper.Bank
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TieBookWrapper
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open scoped Classical

variable {M : DisjointPaddedMerger}
def create (M : DisjointPaddedMerger) : Machine M :=
  seq (M.createCore.bank 6) (embed M makeBook)

theorem create_runs (d : Directory) (I : Inputs) (s : State M) (f : Heap) (a b : List ℕ)
    (legal : I.Legal) (heap : s.heap = f) (ds : DirStored10 d f I.points)
    (left : Packet10 d f ((view s).reg 0) I.left a) (right : Packet10 d f ((view s).reg 1) I.right b)
    (na : a.Nodup) (nb : b.Nodup) :
    ∃ t dir m k work, (create M).Runs s t work (rate M * volume I + f.keys.card) ∧
      Output M d dir I k (view t) f m I.visible ∧ work+k ≤ rate M * volume I := by
  obtain ⟨y,r,u,k,c,w,run,top,core,ret,fee⟩ :=
    M.createCore_runs d I (body s) f a b legal heap ds left right na nb
  obtain ⟨z,one,h,e,root,_⟩ := call_runs run
  obtain ⟨j,i,m,go,out⟩ := makeBook_runs (s:=view z) legal core ds (root.trans top)
    (by rw [h,e];exact ret)
  obtain ⟨t,two,eq⟩ := embed_runs go
  rw [← eq] at out
  have sz := one.output_size
  have le := visibleSize I
  refine ⟨t,i,m,k,_,(Routine.seq_runs (bank M 8) one two).mono le_rfl ?_,out,?_⟩
  all_goals rw [rate,Nat.add_mul,Nat.mul_assoc];unfold volume at *
  · rw [sizeView];omega
  omega

def openFree : Micro := .seqList [.read 9 1 0,.read 9 0 1,.free 9,.copy 1 9]
def freeBook : Code := .seq 8 (openFree.toRoutine 8) (freeSpine 3 0 2 8)
def reclaim (M : DisjointPaddedMerger) : Machine M :=
  seq (embed M freeBook) (M.reclaimCore.bank 6)

theorem freeBook_runs {s : Mem} {b f : Heap} {v : Data} {S : Set Point} {m : Name}
    {dir r : ℕ} {w : Word} (book : Book v S m b w) (n : dir ∉ b ∪ f)
    (h : s.heap = (b ∪ f).insert dir (header r w)) (sep : b.Disjoint f) (ptr : s.reg 9 = .ptr dir) :
    ∃ t, freeBook.Runs s t (7*b.keys.card+11) s.size ∧ t.heap = f ∧ t.reg 9 = .ptr r := by
  let y : Mem := ⟨(((s.put 0 w).put 1 (.ptr r)).put 9 (.ptr r)).reg,b ∪ f⟩
  have erase : ((b ∪ f).insert dir (header r w)).erase dir = b ∪ f := by
    apply Finmap.ext_lookup; intro i
    by_cases e : i = dir
    · subst i;rw [Finmap.lookup_erase,Finmap.lookup_eq_none.mpr n]
    rw [Finmap.lookup_erase_ne e,Finmap.lookup_insert_of_ne _ e]
  have ev : openFree.exec s = some y := by
    simp +decide [openFree,Step.seqList,Step.exec,Store.put,ptr,h,y,header,mkRow]
    exact erase
  have go : (openFree.toRoutine 8).Runs s y 7 s.size := (Step.sound _ _ ev).1
  obtain ⟨ids,k,nd,sp⟩ := book.spine
  obtain ⟨t,run,heap,_,_,reg⟩ := freeSpine_runs 3 0 2 8 (s:=y) (by decide) (by decide)
    (by decide) rfl sep k nd (by simpa +decide [y,Store.put] using sp)
  rw [k,List.toFinset_card_of_nodup nd]
  exact ⟨t,(Routine.seq_runs 8 go run).mono (by omega) (max_le le_rfl go.output_size),heap,
    (reg 9 (by decide) (by decide) (by decide)).trans (by simp [y,Store.put])⟩

end DCH.Unified.Merger.TieBookWrapper
