module
public import DCH.Unified.Merger.TieBookWrapper.Session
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
  {f : Heap} {m : Name} {l : Word} {H : Finset Point} {p : Point} {side : Bool}

def restore (side : Bool) : Micro :=
  .seqList [.copy 12 1,.copy 0 3,.const (if side then 1 else 0) 4]
def retag (side : Bool) : Code := .seq 8 ((restore side).toRoutine 8) (redirect.toRoutine 8)

theorem retag_runs {s : Mem} {u y : Name} {c b : Heap} {w : Word}
    (flags : Tie.Flags I H) (mp : p ∈ I.visible) (present : p ∈ I.side side)
    (core : M.CoreRep d r I (Tie.prepare I H side p) y k c)
    (bk : Book (values d I H u) (scope I) m b w)
    (x : Split s.heap c (b ∪ tailHeap f dir r w)) (bf : b.Disjoint (tailHeap f dir r w))
    (nf : dir ∉ f) (top : s.reg 9 = .ptr r) (cur : s.reg 0 = .ptr (y p))
    (pivot : s.reg 10 = .ptr (m p)) (root : s.reg 11 = .ptr dir) (back : s.reg 12 = l)
    (keep : ∀ q ∈ I.visible, q ≠ p → y q = u q) :
    ∃ t, (retag side).Runs s t 9 s.size ∧ Ready M d dir I (Tie.prepare I H side p) k m p l t f := by
  let j := ((s.put 1 l).put 3 (.ptr (y p))).put 4 (bit side)
  have ev : (restore side).exec s = some j := by
    simp +decide [restore,Step.seqList,Step.exec,Store.put,cur,back,j,bit]
  have go : ((restore side).toRoutine 8).Runs s j 5 s.size := (Step.sound _ _ ev).1
  obtain ⟨a,cf⟩ := x.swap bf
  let z := values d I (Tie.prepare I H side p) y
  have same (q) (mq : q ∈ scope I) (ne : q ≠ p) : z q = values d I H u q := by
    simp only [z,values,keep q (mem_scope.mp mq) ne,Tie.leader,Tie.prepare_other ne]
  obtain ⟨t,g,run,h,book,reg,_⟩ := redirect_runs (s:=j) a bk (mem_scope.mpr mp)
    (by simp +decide [j,Store.put,pivot]) (z:=z) (by simp +decide [j,Store.put,z,values])
    (by simp +decide [j,Store.put,z,values,flags.target present]) rfl same
  obtain ⟨sp,gf⟩ := h.swap cf
  refine ⟨t,(Routine.seq_runs 8 go run).mono le_rfl (max_le le_rfl go.output_size),
    ⟨⟨r,y,c,g,w,core,book,sp,gf,?_,?_⟩,?_,?_,?_,?_,nf⟩⟩
  all_goals simp +decide [reg,j,Store.put,top,cur,pivot,root,back]

def flip (M : DisjointPaddedMerger) (side : Bool) : Machine M :=
  seq ((M.flipCore (!side)).bank 6) (embed M (retag side))
def prepare (M : DisjointPaddedMerger) (side : Bool) : Machine M :=
  ifEq (bank M 2) (bank M 3) (.skip _ _) (flip M side)

theorem prepare_runs {s : State M} (a : Ready M d dir I H k m p l (view s) f)
    (legal : I.Legal) (flags : Tie.Flags I H) (mp : p ∈ I.visible) (present : p ∈ I.side side)
    (ds : DirStored10 d f I.points) (want : (view s).reg 2 = bit side)
    (haveBit : (view s).reg 3 = bit (Tie.leader I H p)) :
    ∃ t k' work, (prepare M side).Runs s t work ((M.C+1)*volume I+f.keys.card) ∧
      Ready M d dir I (Tie.prepare I H side p) k' m p l (view t) f ∧ work+k' ≤ k+M.C+11 := by
  obtain ⟨r,u,c,b,w,core,bk,x,bf,top,cur⟩ := a.parts
  have frame := frameSize bk bf a.fresh
  have budget : M.C*volume I+(b ∪ tailHeap f dir r w).keys.card ≤
      (M.C+1)*volume I+f.keys.card := by rw [Nat.add_mul,one_mul];omega
  by_cases own : Tie.leader I H p = side
  · have eq := want.trans (haveBit.trans (congrArg bit own)).symm
    have sz : s.size ≤ (M.C+1)*volume I+f.keys.card := by
      rw [← sizeView,Store.size,x.size]
      exact (Nat.add_le_add (M.live_space core) le_rfl).trans budget
    exact ⟨s,k,1,(chooseYes (Q:=flip M side) eq (Routine.skip_runs s)).mono le_rfl sz,
      by rw [Tie.prepare,ite_eq_left own];exact a,by omega⟩
  obtain ⟨rfl,win,left,right,_⟩ := flags.hidden present own
  have ne : (view s).reg 2 ≠ (view s).reg 3 := by rw [want,haveBit,win];simp [bit]
  obtain ⟨y,v,k',g,cost,run,h,sep,tr,loc,rep,stable,fee⟩ := M.flipCore_runs false p (body s) _
    core legal flags mp left right win x.eq x.sep (growDir ds (Finset.Subset.refl _) (growFrame bf a.fresh))
    top cur
  obtain ⟨z,one,heap,e0,e9,e10,e11,e12⟩ := call_runs run
  obtain ⟨j,go,out⟩ := retag_runs (s:=view z) flags mp present rep bk ⟨heap.trans h,sep⟩ bf
    a.fresh (e9.trans tr) (e0.trans loc) (e10.trans a.pivot) (e11.trans a.root) (e12.trans a.backup) stable
  obtain ⟨t,two,eq⟩ := embed_runs go
  rw [← eq] at out
  have sz := one.output_size
  have path : (flip M true).Runs s t (cost+1+9) ((M.C+1)*volume I+f.keys.card) :=
    (Routine.seq_runs (bank M 8) one two).mono le_rfl (by rw [sizeView];omega)
  exact ⟨t,k',_,chooseNo (P:=.skip _ _) ne path,out,by omega⟩

end DCH.Unified.Merger.TieBookWrapper
