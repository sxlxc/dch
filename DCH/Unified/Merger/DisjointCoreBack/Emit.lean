module
public import DCH.Unified.Merger.DisjointCoreBack.Links
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore
open TieBookWrapper (Heap Row Mem Micro Split)
open FingerTree24Mut (Step)
open MergerBands
open scoped Classical

open TieBookWrapper (Tape Returned bit reverseTape reverse_runs)
namespace Hull
variable {s : Mem} {h f g : Heap} {v : TieBookWrapper.Data} {ps acc : List Point} {a b : ℕ}

def ids (v : TieBookWrapper.Data) (ps : List Point) := ps.map fun q => (v q).inner
def Payload (v : TieBookWrapper.Data) (h : Heap) (ps : List Point) :=
  ∀ p ∈ ps, Field h (v p).inner 0 (.ptr (v p).base) ∧ Field h (v p).inner 4 (bit (v p).side)

def Forward (v : TieBookWrapper.Data) (h : Heap) (a b : ℕ) (ps : List Point) :=
  ∀ e ∈ chain a b (ids v ps), Field h e.1 9 (.ptr e.2)

theorem Forward.peek (m : Forward v h a b ps) :
    Field h a 9 (word b (ids v ps)) := by
  cases ps with
  | nil => exact m (a,b) List.mem_cons_self
  | cons q qs => exact m (a,(v q).inner) List.mem_cons_self

def emitCell : Micro := .seqList [.read 1 0 3,.read 1 4 4,.read 1 9 5,
  .alloc 6,.write 6 0 3,.write 6 1 0,.write 6 3 1,.write 6 4 4,.copy 6 0,.copy 5 1]
def emitLoop := repeatWhileNeq 1 2 8 (emitCell.toRoutine 8)

theorem emitLoop_runs (sp : Split s.heap g (h ∪ f)) (tape : Tape v g (s.reg 0) acc)
    (payload : Payload v h ps) (links : Forward v h a b ps)
    (end_ : b ∉ ids v ps) (cur : s.reg 1 = word b (ids v ps)) (stop : s.reg 2 = .ptr b) :
    ∃ t k, emitLoop.Runs s t (21*ps.length+1) (s.size+ps.length) ∧ Split t.heap k (h ∪ f) ∧
      Tape v k (t.reg 0) (ps.reverse++acc) ∧ t.reg 9 = s.reg 9 := by
  induction ps generalizing s g a acc with
  | nil => exact ⟨s,g,whileNeq_done (cur.trans stop.symm),sp,tape,rfl⟩
  | cons q qs ih =>
    have tail : Forward v h (v q).inner b qs := fun _ m => links _ (.tail _ m)
    obtain ⟨⟨r,lk,base⟩,⟨u,rd,side⟩⟩ := payload _ List.mem_cons_self
    obtain ⟨z,l,n⟩ := tail.peek
    have er := Option.some.inj (rd.symm.trans lk)
    subst u
    have ez := Option.some.inj (l.symm.trans lk)
    subst z
    change s.reg 1 = .ptr (v q).inner at cur
    have read : s.heap.lookup (v q).inner = some r := by
      rw [sp.eq];exact TieBookWrapper.rightRead sp.sep (TieBookWrapper.leftRead lk)
    let i := s.heap.keys.sup Nat.succ
    let y := (((s.put 3 (r 0)).put 4 (r 4)).put 5 (r 9)).put 6 (.ptr i)
    let t : Mem := ⟨((y.put 0 (.ptr i)).put 1 (r 9)).reg,s.heap.insert i (Report.cell v q (s.reg 0))⟩
    have ev : emitCell.exec s = some t := by
      simp +decide [emitCell,Step.seqList,Step.exec,t,y,Store.put,cur,read,base,side,i]
      congr 1;funext j;fin_cases j <;> rfl
    have go : (emitCell.toRoutine 8).Runs s t 19 (s.size+1) := (Step.sound _ _ ev).1
    obtain ⟨ng,nf⟩ := sp.fresh (fresh_notMem_heap _)
    have fresh : Tape v (g.insert i (Report.cell v q (s.reg 0))) (t.reg 0) (q::acc) :=
      Report.prepend tape ng
    obtain ⟨ne,off⟩ := not_or.mp (mt List.mem_cons.mpr end_)
    obtain ⟨w,k,run,out,done_,keep⟩ := ih (s:=t) (sp.insert nf _) fresh
      (fun _ m => payload _ (.tail _ m)) tail off n stop
    have diff : s.reg 1 ≠ s.reg 2 := by simp [cur,stop,Ne.symm ne]
    have sz := go.output_size
    exact ⟨_,_,(whileNeq_step diff go run).mono (by simp;omega) (by simp;omega),
      out,by simpa using done_,keep⟩

def emit : TieBookWrapper.Code := .seq 8 (rRead 1 9 1)
  (.seq 8 emitLoop (.seq 8 reverseTape (rCopy 1 0)))

theorem emit_runs (p : Split s.heap h f) (payload : Payload v h ps)
    (links : Forward v h a b ps) (end_ : b ∉ ids v ps) (cur : s.reg 1 = .ptr a)
    (stop : s.reg 2 = .ptr b) (nil : s.reg 0 = .nil) :
    ∃ t, emit.Runs s t (30*ps.length+12) (s.size+ps.length) ∧ t.reg 9 = s.reg 9 ∧
      Returned v t.heap h f (t.reg 0) ps := by
  obtain ⟨r,lk,n⟩ := links.peek
  let u := s.put 1 (r 9)
  have sp : Split u.heap ∅ (h ∪ f) := ⟨p.eq.trans Finmap.empty_union.symm,TieBookWrapper.emptySep _⟩
  have empty : Tape v ∅ (u.reg 0) [] := ⟨[],by simp,by simp,nil,.nil⟩
  obtain ⟨y,k,go,part,tape,keep⟩ := emitLoop_runs sp empty payload links end_ n stop
  rw [List.append_nil] at tape
  obtain ⟨w,m,rev,out,result,_,_,_,save⟩ := reverse_runs part tape
  rw [List.reverse_reverse] at result
  rw [List.length_reverse] at rev
  have le : y.size ≤ s.size+ps.length := go.output_size
  have sz := rev.output_size
  refine ⟨_,(Routine.seq_runs 8 (rRead_runs s 1 9 1 cur (p.read lk))
    (Routine.seq_runs 8 go (Routine.seq_runs 8 rev (rCopy_runs w 1 0)))).mono (by omega) ?_,
    save.trans keep,⟨m,out.eq,out.sep,p.sep,?_⟩⟩
  · change max s.size (max (s.size+ps.length) (max y.size w.size)) ≤ _
    omega
  simpa [Store.put] using result

end Hull

end DCH.Unified.Merger.DisjointCoreBack
