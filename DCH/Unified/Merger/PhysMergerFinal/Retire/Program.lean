module
public import DCH.Unified.Merger.PhysMergerFinal.Retire.Descriptors
import Mathlib.Tactic

/-! Retire a worklist head, preserving all unrelated records and returning the physical tail. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Retire
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open DCH.JoinDelete.Physical (Directory)
open scoped Classical
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open SplitterFast (fastSplitter)


def program (sd : Bool) : Machine :=
  .seq (port 27) (tree sd) (.seq (port 27) ((endpoint false).toRoutine (port 27))
    (.seq (port 27) ((endpoint true).toRoutine (port 27)) (pop.toRoutine (port 27))))

def rate := treeRate + 28

structure Result (s t : State) (z : SiteData) (zs : List SiteData) : Prop where
  deleted : Deletes s.heap t.heap z.ids
  work : Worklist t.heap zs
  head : bankRegs t 0 = front (zs.map SiteData.addr)
  saved_other : ∀ j ≠ laneReg 0, saved t j = saved s j

variable {x : Data} {sd : Bool} {s t : State} {z : SiteData} {zs : List SiteData} {l r : Word}

theorem Result.keep (a : Result s t z zs) (i : Fin 32) (ne : i ≠ 0) :
    bankRegs t i = bankRegs s i :=
  a.saved_other _ (fun eq => ne (Fin.ext (congrArg (@Fin.val R_core) eq)))

theorem Result.released (a : Result s t z zs) {k : ℕ}
    (go : (program sd).Runs s t k s.size) :
    let P := program sd
    ∃ last, P.code last = .halt ∧ ∃ call : P.machine.Call (P.state P.first s) (P.state last t),
      call.time ≤ k ∧ call.space ≤ s.size ∧
      ∀ i ∈ z.ids, ∃ u ∈ call.states, Hardware.Releases u i := by
  obtain ⟨last,halt,call,time,space,release⟩ := Hardware.audited go
  exact ⟨last,halt,call,time,space,
    fun i m => release i (.inl (a.deleted.live _ m)) (a.deleted.gone _ m)⟩

private theorem next_runs {d : BoundRec} {done : List ℕ} {row : Row} {stop : Word}
    (east : Bool) (cur : bankRegs t 0 = .ptr z.addr)
    (site : s.heap.lookup z.addr = some row)
    (field : row (if east then 3 else 2) = .ptr d.addr)
    (lk : s.heap.lookup d.addr = some (boundRow d stop))
    (lines : ∀ l ∈ d.line, s.heap.lookup l.addr = some (lineRow l))
    (a : Deletes s.heap t.heap done) (header : z.addr ∉ done)
    (nd : (done ++ boundIds d).Nodup) :
    ∃ v, ((endpoint east).toRoutine (port 27)).Runs t v 10 t.size ∧
      Deletes s.heap v.heap (done ++ boundIds d) ∧ saved v = saved t := by
  have off (i) (mi : i ∈ boundIds d) : i ∉ done :=
    fun mem => (List.nodup_append.mp nd).2.2 _ mem _ mi rfl
  have live : ∀ l ∈ d.line, l.addr ∈ t.heap := by
    intro line ml
    have dis := off line.addr (by simp [boundIds,show d.line = some line from ml])
    exact Finmap.mem_of_lookup_eq_some ((a.away _ dis).trans (lines _ ml))
  obtain ⟨v,go,out,bank⟩ := endpoint_runs east cur ((a.away _ header).trans site) field
    ((a.away _ (off d.addr (by simp [boundIds]))).trans lk) live (List.nodup_append.mp nd).2.1
  exact ⟨v,go,a.trans out,bank⟩

theorem program_runs (cur : bankRegs s 0 = .ptr z.addr)
    (src : StampedPayload x sd s.heap z l r) (work : Worklist s.heap (z::zs))
    (nd : ((z::zs).flatMap SiteData.ids).Nodup) :
    ∃ t, (program sd).Runs s t (rate * (1+z.inner.length)) s.size ∧
      Hardware.Audited (program sd) s t (rate * (1+z.inner.length)) s.size ∧ Result s t z zs := by
  rw [List.flatMap_cons] at nd
  obtain ⟨one,_,dis⟩ := List.nodup_append.mp nd
  obtain ⟨full,_,headers⟩ := List.nodup_append.mp (order_nodup src.plain one)
  have hd : z.addr ∉ z.storage.keys.toList ++ boundIds z.lo ++ boundIds z.hi :=
    fun m => headers _ m _ List.mem_cons_self rfl
  have hd' := fun m => hd (List.mem_append_left _ m)
  have hd'' := fun m => hd' (List.mem_append_left _ m)
  obtain ⟨⟨p,q,l',r',a,b,read,lo,hi⟩,tail⟩ := work
  obtain ⟨u,part,sp,bank⟩ := tree_runs cur src
  have arg : bankRegs u 0 = .ptr z.addr := (congrFun bank _).trans cur
  obtain ⟨v,left,dropL,saveL⟩ := next_runs (s:=s) false arg read (d:=z.lo) rfl lo
    (fun line m => src.lines line (.inl m)) (Deletes.split sp) hd'' (List.nodup_append.mp full).1
  have arg' : bankRegs v 0 = .ptr z.addr := (congrFun saveL _).trans arg
  obtain ⟨y,right,dropR,saveR⟩ := next_runs (s:=s) true arg' read (d:=z.hi) rfl hi
    (fun line m => src.lines line (.inr m)) dropL hd' full
  have arg'' : bankRegs y 0 = .ptr z.addr := (congrFun saveR _).trans arg'
  obtain ⟨t,finish,gone,head,keep⟩ := pop_runs arg'' ((dropR.away _ hd).trans read)
  have deleted := (dropR.trans gone).congr (order_mem src.plain)
  have run : (program sd).Runs s t (rate * (1+z.inner.length)) s.size := by
    refine (Routine.seq_runs (port 27) part (Routine.seq_runs (port 27) left
      (Routine.seq_runs (port 27) right finish))).mono ?_ ?_
    · rw [rate,Nat.add_mul _ 28];omega
    have su := part.output_size
    have sv := left.output_size.trans su
    exact max_le le_rfl (max_le su (max_le sv (right.output_size.trans sv)))
  refine ⟨t,run,Hardware.audited run,deleted,?_,head,?_⟩
  · exact Phase.worklist_move tail (fun i mi _ rd =>
      (deleted.away _ (fun m => dis _ m _ mi rfl)).trans rd)
  intro j ne
  rw [keep j ne,saveR,saveL,bank]

end DCH.Unified.Merger.PhysMergerFinal.Start.Retire
