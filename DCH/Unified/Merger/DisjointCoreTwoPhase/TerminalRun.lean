module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.TerminalBill
public import DCH.Unified.Merger.DisjointCoreTwoPhase.TerminalFrame
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open Engine Fusion Dispatch
open scoped Classical

variable {side : Bool}

open DisjointCoreBack

variable {s v t : State} {d : WindowData} {J : Inputs} {G : Finset Point}
    {old : ℕ} {xs zs ys : List SiteData} {g : Heap}

theorem Engine.Fused.trivial (built : Fused side v g [] zs ys) :
    v.heap = g ∧ zs = [] ∧ ys = [] := by
  have rows := built.cells
  generalize v.heap = h at rows ⊢
  cases rows
  exact ⟨rfl,rfl,rfl⟩

theorem terminal_finish (built : Fused side v g [] zs ys)
    (bank : ExitBank s (candidates side v)) (nil : saved (candidates side v) (Emit.source 3) = .nil) :
    ∃ t, (Routine.seq (port 27) (phaseTwoRoutine side) Cleanup.finish).Runs v t 98 v.size ∧
      t.heap = g ∧ t.reg (port 0) = .nil ∧ t.reg (port 8) = .nil ∧
      t.reg (port 9) = saved s (cell 33) := by
  obtain ⟨hp,rfl,rfl⟩ := built.trivial
  obtain ⟨w,b,k,two,last⟩ := phaseTwoRoutine_runs (fuse_to_phaseTwo_nil built)
  obtain ⟨eq,rfl⟩ := last.visited.from_nil
  have bound : k ≤ 1 := last.bill.trans (by simp [Phase.input,archiveReserve])
  have fields := bank.after last.visited
  obtain ⟨t,run,heap,pos,z,dir⟩ := Cleanup.finish_nil fields.reclaimed (eq.symm ▸ nil)
  have sz : w.size = v.size := by rw [eq];rfl
  exact ⟨t,(Routine.seq_runs (port 27) two run).mono
    (by rw [show Cleanup.cost 0 0 = 80 from rfl];omega) (by omega),
    by rw [heap,eq];exact hp,pos,z,dir.trans fields.directory⟩

theorem terminal_queue_ready (input : OpenedFrame s d J G old xs)
    (off : ∀ i ∉ xs.flatMap SiteData.ids, t.heap.lookup i = s.heap.lookup i)
    (head : t.reg (port 0) = .nil) (nil : t.reg (port 8) = .nil)
    (dir : t.reg (port 9) = saved s (cell 33)) :
    ∃ f, Split t.heap d.directory f ∧ Nonempty (QueueInput (queueMem t) [] f f) := by
  have sub : Seed.Contains d.directory t.heap := by
    intro i r read
    rw [off _ (fun m => input.tape_off _ m (Finmap.mem_of_lookup_eq_some read))]
    exact input.tape _ _ read
  obtain ⟨f,sp,_⟩ := DisjointCoreFront.separate sub
  have path := input.records.rows
  rw [← input.directory,← dir] at path
  exact ⟨f,sp,⟨⟨⟨d.directory,d.entries,∅,sp,path,input.records.keys,input.records.unique,
    input.records.cap,by trivial,by simp,fun _ _ lk => lk,head,nil⟩,
    by simp [dividers],by simp,by simp [dividers]⟩⟩⟩

theorem twoPhaseCoreRoutine_runs_terminals (side : Bool) (input : OpenedFrame s d J G old xs)
    (nil : saved s (Emit.source 2) = .nil)
    (cells : ∀ z ∈ xs, action z = .terminal ∧ z.inner = []) :
    let zs := xs.map Phase.sealEmpty
    ∃ t work, (twoPhaseCoreRoutine side).Runs s t work (s.size+1) ∧
      work + archiveReserve zs ≤ archiveReserve xs + C_tp ∧
      archiveReserve zs = 0 ∧ (∀ z ∈ zs, Clean t.heap z) ∧
      t.heap.keys = s.heap.keys ∧ (∀ i ∉ xs.flatMap SiteData.ids, t.heap.lookup i = s.heap.lookup i) ∧
      ∃ f, Split t.heap d.directory f ∧ Nonempty (QueueInput (queueMem t) [] f f) := by
  intro zs
  obtain ⟨u,a,i,one,first⟩ := phaseOneRoutine_runs_regular (window_phaseOne_valid_terminals input nil cells)
    ((input.terminal_queue nil cells).regular input.previous_nil)
  obtain ⟨order,f,rows,rest⟩ := phaseOne_to_fuse_terminals input nil cells first
  obtain ⟨v,js,g,fs,ys,k,middle,built,ret,rep,bank,ev,fee⟩ := phaseOne_to_fuse_mixed side input first rows
  have empty : js = [] := List.length_eq_zero_iff.mp rep.length_eq.symm
  subst js
  obtain ⟨t,last,hp,hd,z,dir⟩ := terminal_finish built bank
    (ev.trans ((input.terminal_queue nil cells).state first.visited).1.events)
  obtain ⟨keys,frame⟩ := rest _ _ ret
  have off (i) (mi : i ∉ xs.flatMap SiteData.ids) : t.heap.lookup i = s.heap.lookup i := by
    rw [hp]
    apply frame
    intro m
    obtain ⟨y,mem,inside⟩ := List.mem_flatMap.mp m
    rw [← List.mem_reverse,order] at mem
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp mem
    have emp := ((input.sites x mx).empty_root (cells x mx).2).2
    exact mi (List.mem_flatMap.mpr ⟨x,mx,by
      simpa [SiteData.ids,Phase.sealEmpty,Archive.suspend,SiteData.install,emp] using inside⟩)
  obtain ⟨u',cheap⟩ := (input.terminal_queue nil cells).drain_bill input.zero input.previous_nil
  have eq := same_result cheap one
  subst u'
  have run := Routine.seq_runs (port 27) cheap (Routine.seq_runs (port 27) middle last)
  have sz := middle.output_size
  rw [show space [] = 0 from rfl] at sz
  have us := one.output_size
  have zero : archiveReserve zs = 0 := by
    apply List.sum_eq_zero
    intro x m
    obtain ⟨y,mem,rfl⟩ := List.mem_map.mp m
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp mem
    change rate_sp*0 + I_walk*z.inner.length = 0
    simp [(cells z mz).2]
  refine ⟨t,_,run.mono le_rfl (by rw [show space [] = 0 from rfl];omega),?_,zero,?_,by rw [hp,keys],off,
    terminal_queue_ready input off hd z dir⟩
  · have len := congrArg List.length order
    rw [List.length_map,List.length_reverse] at len
    rw [show charges [] = 0 from rfl,← reverse_reserve a.done,order] at fee
    have := input.length
    have := terminal_price
    unfold zs at zero ⊢
    omega
  rw [hp]
  unfold zs
  rw [← order]
  exact ret.rows.2.2

end DCH.Unified.Merger.DisjointCoreTwoPhase
