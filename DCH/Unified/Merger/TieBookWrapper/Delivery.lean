module
public import DCH.Unified.Merger.TieBookWrapper.Probe
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TieBookWrapper
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open scoped Classical

variable {s : Mem} {a b f : Heap} {v z : Data} {name : Name} {p : Point} {d : Directory}
  {I : Inputs} {side : Bool} {L : List Point}
open Tie.Book (scope mem_scope)

def consume : Micro := .seqList [.read 0 3 3,.read 0 4 4,.free 0,.clear 0]
def refresh : Code := .seq 8 (consume.toRoutine 8) (redirect.toRoutine 8)
def issue : Code := .seq 8 detach publish
def deliver : Code := .seq 8 ((probe 10 0).toRoutine 8) (ifEq 6 8 issue refresh)

theorem refresh_runs (x : Split s.heap a (b ∪ f)) (bf : b.Disjoint f)
    (tape : Tape z a (s.reg 0) [p]) (book : Book v (scope I) name b (s.reg 5))
    (mp : p ∈ I.visible) (ptr : s.reg 10 = .ptr (name p))
    (base : (z p).base = (v p).base) (same : ∀ q ∈ I.visible, q ≠ p → z q = v q) :
    ∃ t, refresh.Runs s t 11 s.size ∧ Published z d t f (scope I) name [] ∧ t.reg 9 = s.reg 9 := by
  obtain ⟨i,r,e,l,_,u,y,q⟩ := tape.cons
  let t : Mem := ⟨(((s.put 3 (r 3)).put 4 (r 4)).put 0 .nil).reg,s.heap.erase i⟩
  have m : i ∈ s.heap := Finmap.mem_of_lookup_eq_some (x.read l)
  have ev : consume.exec s = some t := by
    simp +decide [consume,Step.seqList,Step.exec,Store.put,t,e,x.read l,m]
  have go : (consume.toRoutine 8).Runs s t 7 s.size := (Step.sound _ _ ev).1
  have sp : Split t.heap b f := ⟨by
    change s.heap.erase i = _
    rw [(x.erase (Finmap.mem_of_lookup_eq_some l)).eq,q.nil.2,Finmap.empty_union],bf⟩
  obtain ⟨j,g,run,h,bk,reg,_⟩ := redirect_runs sp book (mem_scope.mpr mp)
    (by simp +decide [t,Store.put,ptr]) (z:=z) (by simp +decide [t,Store.put,u])
    (by simp +decide [t,Store.put,y]) base (fun q mq => same q (mem_scope.mp mq))
  refine ⟨j,(Routine.seq_runs 8 go run).mono le_rfl (max_le le_rfl go.output_size),
    ⟨g,∅,by simpa using h,emptySep _,?_,?_⟩,?_⟩
  · simpa +decide [reg,t,Store.put] using bk
  · rw [reg,show t.reg 0 = .nil by simp [t,Store.put]];exact Public.empty ..
  simp +decide [reg,t,Store.put]

local notation "J" => I.replace side p L

theorem issue_runs (edit : LegalReplace I side p L) (gone : p ∉ (J).points)
    (x : Split s.heap a (b ∪ f)) (bf : b.Disjoint f)
    (tape : Tape z a (s.reg 0) (I.report J)) (book : Book v (scope I) name b (s.reg 5))
    (ptr : s.reg 10 = .ptr (name p)) (base : ∀ q, (z q).base = d.base q)
    (same : ∀ q ∈ I.visible, q ≠ p → z q = v q) :
    ∃ t m, issue.Runs s t (47*(I.report J).length+24) (s.size+2*(I.report J).length) ∧
      Published z d t f (scope J) m (I.report J) ∧ t.reg 9 = s.reg 9 ∧
      ∀ q ∈ I.visible, q ∈ (J).visible → m q = name q := by
  obtain ⟨y,af⟩ := x.swap bf
  obtain ⟨u,g,go,h,bk,r0,r9⟩ := detach_runs y book (mem_scope.mpr edit.exposed) ptr
  obtain ⟨w,gf⟩ := h.swap af
  rw [← r0] at tape
  have next := bk.congr (z:=z) (fun q mq => same q (mem_scope.mp mq.1) mq.2)
  obtain ⟨t,m,run,out,top,keep⟩ := publish_runs w gf tape next (Tie.Book.report_nodup ..)
    (fun _ mq ms => of_decide_eq_true (List.mem_filter.mp mq).2 (mem_scope.mp ms.1)) (fun q _ => base q)
  rw [Tie.Book.difference edit gone] at out
  have sz := go.output_size
  refine ⟨t,m,(Routine.seq_runs 8 go run).mono (by omega) (by omega),out,top.trans r9,?_⟩
  intro q mq nj
  exact keep q ⟨mem_scope.mpr mq,by rintro (rfl : q = p);exact gone (Tie.visible_point nj)⟩

end DCH.Unified.Merger.TieBookWrapper
