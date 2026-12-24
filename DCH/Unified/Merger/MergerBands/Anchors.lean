module

public import DCH.Unified.Merger.MergerBands.Load
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerBands
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter
open FingerTree24Mut (Step)
open scoped Classical

namespace Patch
open SymbolicApply

def Anchor (h : Rows 10) (w : Word) : Option TaggedPoint → Prop
  | none => w = .nil
  | some p => ∃ i, w = .ptr i ∧ TaggedPointRow h i p

def get (i : Fin 16) : Step 16 10 :=
  .seqList [.copy i 7,.read 7 0 3,.read 7 1 4,.read 7 2 5]

def anchor (i : Fin 16) : CertRefine.Program :=
  ifEq i 8 (.skip _ _) (.seq 8 ((get i).toRoutine 8) (push.toRoutine 8))

theorem anchor_runs {s : Mem} {h f : Rows 10} {xs : List Entry} {a : Option TaggedPoint}
    (i : Fin 16) (src : Anchor f (s.reg i) a) (acc : Acc s h f xs) :
    ∃ t g ys, (anchor i).Runs s t 20 (s.size+a.toList.length) ∧ Acc t g f ys ∧
      ys.map Prod.snd = a.toList ++ xs.map Prod.snd ∧
      t.reg 0 = s.reg 0 ∧ t.reg 11 = s.reg 11 := by
  cases a with
  | none =>
    have eq : s.reg i = s.reg 8 := Eq.trans src acc.nil.symm
    exact ⟨s,h,xs,(ifEq_true eq (Routine.skip_runs s)).mono (by decide) (by simp),acc,rfl,rfl,rfl⟩
  | some p =>
    obtain ⟨j,ptr,r,lk,x,y,z⟩ := src
    have rd : s.heap.lookup j = some r := acc.heap ▸ under acc.sep lk
    let u := (((s.put 7 (.ptr j)).put 3 (.scalar p.pt.1)).put 4 (.scalar p.pt.2)).put
      5 (.scalar p.tag.code)
    have ev : (get i).exec s = some u := by
      simp +decide [get,Step.seqList,Step.exec,ptr,rd,x,y,z,u,Store.put]
    have read : ((get i).toRoutine 8).Runs s u 7 s.size := (Step.sound _ _ ev).1
    have start : Acc u h f xs := by
      refine ⟨?_,acc.heap,acc.sep,by simp +decide [u,Store.put,acc.nil]⟩
      rw [show u.reg 1 = s.reg 1 by simp +decide [u,Store.put]];exact acc.toChain
    obtain ⟨v,g,k,go,out,keep,save⟩ := push_runs start p (by simp +decide [u,Store.put])
      (by simp +decide [u,Store.put]) (by simp [u,Store.put])
    have ne : s.reg i ≠ s.reg 8 := by simp [ptr,acc.nil]
    have sz : u.size = s.size := rfl
    exact ⟨v,g,_,(ifEq_false ne (Routine.seq_runs 8 read go)).mono le_rfl (by simp [sz]),
      out,rfl,keep.trans (by simp +decide [u,Store.put]),save.trans (by simp +decide [u,Store.put])⟩

def window (side : Bool) (a b : Option TaggedPoint) (L : List Point) :=
  a.toList ++ tagged (Seed.label side) L ++ b.toList

theorem window_length (side : Bool) (a b : Option TaggedPoint) (L : List Point) :
    (window side a b L).length ≤ L.length+2 := by
  cases a <;> cases b <;> simp [window,tagged]

def splice (side : Bool) : CertRefine.Program :=
  .seq 8 Copy.init (.seq 8 (anchor 10) (.seq 8 (loop (Seed.label side)) (.seq 8 (anchor 11) finish)))

theorem splice_runs {s : Mem} {d : Directory} {pool : Finset Point}
    {L : List Point} {ads : List ℕ} {a b : Option TaggedPoint}
    (side : Bool) (dir : DirStored10 d s.heap pool) (sub : ∀ p ∈ L, p ∈ pool)
    (pkt : Packet10 d s.heap (s.reg 0) L ads)
    (left : Anchor s.heap (s.reg 10) a) (right : Anchor s.heap (s.reg 11) b) :
    let n := (window side a b L).length
    ∃ t g ys, (splice side).Runs s t (32*n+53) (s.size+n) ∧
      t.heap = g ∪ s.heap ∧ g.Disjoint s.heap ∧ Chain g (t.reg 0) ys ∧
      ys.map Prod.snd = window side a b L ∧ g.keys.card = n ∧
      t.reg 0 = patchNextWord ys ∧ PatchListRows t.heap (t.reg 0) ys := by
  let u := (s.put 8 .nil).put 1 .nil
  have init : Copy.init.Runs s u 3 s.size :=
    (Routine.seq_runs 8 (rClear_runs s 8) (rClear_runs (s.put 8 .nil) 1)).mono le_rfl
      (max_le le_rfl le_rfl)
  have empty : Acc u ∅ s.heap [] := by
    refine ⟨⟨by simp,by simp,?_,by simp,by simp⟩,by simp [u,Store.put],
      fun _ m _ => Finmap.notMem_empty m,by simp +decide [u,Store.put]⟩
    change u.reg 1 = .nil; simp [u,Store.put]
  obtain ⟨v,_,_,pre,st,rev,save,carry⟩ := anchor_runs (a:=a) 10
    (by simpa [u,Store.put] using left) empty
  obtain ⟨w,_,_,read,c,seq,keep⟩ := loop_runs (Seed.label side) dir sub
    (s:=v) (ads:=ads) (by rw [save];simpa [u,Store.put] using pkt) st
  obtain ⟨z,_,xs,post,acc,order,_⟩ := anchor_runs (a:=b) 11
    (by rw [keep,carry];simpa [u,Store.put] using right) c
  obtain ⟨t,g,done,heap,sep,chain⟩ := finish_runs acc
  have result : xs.reverse.map Prod.snd = window side a b L := by
    cases a <;> cases b <;> simp [window,order,seq,rev]
  have len : xs.length = (window side a b L).length := by
    simpa using congrArg List.length result
  have inc : Seed.Contains g t.heap := fun _ _ l => by
    rw [heap,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some l),l]
  have us : u.size = s.size := rfl
  have a₁ := pre.output_size
  have a₂ := read.output_size
  have a₃ := post.output_size
  have n : (window side a b L).length = a.toList.length+L.length+b.toList.length := by
    simp [window,tagged,Nat.add_assoc]
  refine ⟨t,g,xs.reverse,(Routine.seq_runs 8 init (Routine.seq_runs 8 pre
    (Routine.seq_runs 8 read (Routine.seq_runs 8 post done)))).mono (by omega) (by omega),
    heap,sep,chain,result,?_,chain.stored inc⟩
  rw [chain.keys,List.toFinset_card_of_nodup chain.nd,List.length_map,List.length_reverse,len]

end Patch
end DCH.Unified.Merger.MergerBands
