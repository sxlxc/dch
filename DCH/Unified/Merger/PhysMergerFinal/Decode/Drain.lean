module
public import DCH.Unified.Merger.PhysMergerFinal.Decode.Traverse
import Mathlib.Tactic

/-! Pop chunks in original probe order. Prepending each chunk to the
result puts the whole tape in reverse geometric order. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Decode
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion Refine
open FingerTree24Mut (Step)

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params}
  {W : EdgeWindows S (discretize T H)} {s v : State} {g h f : Heap} {b : Bool}
  {z : SiteData} {p q : Word} {j : Job S T H} {d : BandJob} {i : ℕ}
open GuardWindowBridge Schedule
variable {e f' : EdgeEquality S T H}
  {js more : List (Job S T H)} {os xs ys : List Op}
  {rs : List (Report S T H)} {bs : List (StoredBand S T H)}
open Mixed.Sweep (Item sites)
variable {items : List (Item S T H)} {ds es : List Signal}
  {done : List SiteData} {prior fresh : List Event} {base frame : Heap}
open DisjointCoreBack
open Mixed.Sweep (added)
variable {x : Data} {t : State} {item : Item S T H}
  {a c k : ℕ} {loc : Point → Loc}
open DCH.Unified.JoinDelete

variable {o u : Signal} {as₀ bs₀ cs₀ : List Signal} {cs : List (List Signal)}
  {l r w : Word} {i₀ i₁ i₂ : Fin R_tp}
variable {i₃ i₄ : Fin R_tp}

def fetch : Cmd := .seq (.read highHead 8 lowHead) (.read highHead 9 highTip)
def renew : Cmd := .seq (.copy highHead cur) (.copy lowHead highHead)
def drainTurn : Cmd := .seq fetch (.seq (dropPair highHead)
  (.seq (.write highTip 1 cur) renew))
def drain : Machine := repeatWhileNeq highHead zero (port 27) (drainTurn.toRoutine (port 27))

theorem fetch_exec (ch : Chunk s.heap w ds) (ptr : s.reg highHead = start ds .nil) :
    ∃ t, fetch.exec s = some t ∧ t.heap = s.heap ∧ saved t = saved s ∧
      t.reg highHead = start ds .nil ∧ t.reg lowHead = w ∧ t.reg highTip = tip ds := by
  cases ds with
  | nil => exact ch.elim
  | cons o ds =>
    let t := (s.put lowHead w).put highTip (tip (o::ds))
    change s.reg highHead = .ptr o.addr at ptr
    refine ⟨t,?_,rfl,?_,?_⟩
    · simp +decide [fetch,Step.exec,ptr,ch.1,t,Store.put,tag]
    · funext i;simp [t,Store.put,reg_saved,highTip,lowHead,apart]
    simp +decide [t,Store.put,start,ptr]

theorem renew_exec (s : State) :
    ∃ t, renew.exec s = some t ∧ t.heap = s.heap ∧ t.reg highHead = s.reg lowHead ∧
      saved t = Function.update (saved s) (arg 3) (s.reg highHead) := by
  let t := (s.put cur (s.reg highHead)).put highHead (s.reg lowHead)
  refine ⟨t,?_,rfl,?_,?_⟩
  · simp +decide [renew,Step.exec,t,Store.put]
  · simp +decide [t,Store.put]
  funext i
  by_cases eq : i = arg 3
  · subst i;simp [reg_saved,t,Store.put,cur,highHead,apart]
  simp only [reg_saved,t,Store.put,cur,highHead,Function.update_of_ne eq,
    Function.update_of_ne (slots_ne (Fin.val_ne_of_ne eq)),Function.update_of_ne (apart _ _)]

theorem drainTurn_exec (ch : Chunk s.heap w ds) (ptr : s.reg highHead = start ds .nil)
    (line : Tape s.heap .nil es) (nd : (names (ds ++ es)).Nodup)
    (dest : s.reg cur = start es .nil) (nil : s.reg zero = .nil) :
    ∃ t, drainTurn.exec s = some t ∧ Edit s.heap t.heap ds ∧ Tape t.heap .nil (ds ++ es) ∧
      t.reg highHead = w ∧ saved t = Function.update (saved s) (arg 3) (start (ds ++ es) .nil) := by
  obtain ⟨u,read,hp,bank,head,next,last⟩ := fetch_exec ch ptr
  have nz := ch.ne
  have pos : start (ds ++ es) .nil = start ds .nil := by cases ds <;> first | contradiction | rfl
  have part := nd
  rw [names,List.map_append,List.nodup_append'] at part
  rw [←hp] at line ch
  obtain ⟨g,pop,payload,safe⟩ := Chunk.pop (s:=u) ch part.1 head ((congrFun bank (arg 9)).trans nil)
  obtain ⟨v,go,tape,write⟩ := Tape.join (s:=⟨u.reg,g⟩) payload (safe.away.move line part.2.2)
    nd nz last ((congrFun bank (arg 3)).trans dest)
  obtain ⟨t,run,eq,top,regs⟩ := renew_exec ⟨u.reg,v⟩
  have same : t.heap = v := eq
  have out : saved t = Function.update (saved u) (arg 3) (u.reg highHead) := regs
  exact ⟨t,seq_exec read (seq_exec pop (seq_exec go run)),by rw [same,←hp];exact safe.trans write,
    by rw [same];exact tape,top.trans next,by rw [out,bank,head,pos]⟩

def drainCost (n : ℕ) := (drainTurn.cost+2)*n + 1

theorem drain_runs (stack : Stacked s.heap cs) (ptr : s.reg highHead = stackTop cs)
    (line : Tape s.heap .nil es) (nd : (names (cs.flatten ++ es)).Nodup)
    (dest : s.reg cur = start es .nil) (nil : s.reg zero = .nil) :
    ∃ t, drain.Runs s t (drainCost cs.length) s.size ∧ Edit s.heap t.heap cs.flatten ∧
      Tape t.heap .nil (cs.reverse.flatten ++ es) ∧
      saved t = Function.update (saved s) (arg 3) (start (cs.reverse.flatten ++ es) .nil) := by
  induction cs generalizing s es with
  | nil =>
    refine ⟨s,(whileNeq_done (ptr.trans nil.symm)).mono (by simp [drainCost]) le_rfl,
      ⟨fun _ _ => rfl,rfl⟩,line,?_⟩
    change saved s = Function.update (saved s) (arg 3) (start es .nil)
    rw [←dest];exact (Function.update_eq_self ..).symm
  | cons ds cs ih =>
    obtain ⟨ch,more⟩ := stack
    have ne : s.reg highHead ≠ s.reg zero := by
      rw [ptr,nil,stackTop];have := ch.ne;cases ds <;> first | contradiction | simp [start]
    rw [List.flatten_cons] at nd
    have step := nd
    rw [names,List.map_append,List.map_append,List.nodup_append',List.nodup_append'] at step
    have d := List.disjoint_append_left.mp step.2.2
    have together : (names (ds ++ es)).Nodup := by
      rw [names,List.map_append,List.nodup_append'];exact ⟨step.1.1,step.2.1,d.1⟩
    have pass : (names (cs.flatten ++ (ds ++ es))).Nodup := by
      rw [←List.append_assoc]
      exact (((List.perm_append_comm.append_right es).map Signal.addr).nodup_iff).mpr nd
    obtain ⟨u,go,edit,tape,next,bank⟩ := drainTurn_exec ch ptr line together dest nil
    have turnRun : (drainTurn.toRoutine (port 27)).Runs s u drainTurn.cost s.size :=
      (Step.sound _ _ go).1
    obtain ⟨t,run,keep,out,ports⟩ := ih (edit.away.stack more step.1.2.2) next tape pass
      ((congrFun bank (arg 3)).trans (Function.update_self ..))
      ((congrFun bank (arg 9)).trans ((Function.update_of_ne (by decide : arg 9 ≠ arg 3) ..).trans nil))
    rw [List.reverse_cons,List.flatten_append,List.flatten_singleton,List.append_assoc]
    exact ⟨t,(whileNeq_step ne turnRun run).mono (by simp [drainCost,Nat.mul_succ];omega)
      (by have := turnRun.output_size;omega),by rw [List.flatten_cons];exact edit.join keep,
      out,by rw [ports,bank,Function.update_idem]⟩


end DCH.Unified.Merger.PhysMergerFinal.Start.Decode
