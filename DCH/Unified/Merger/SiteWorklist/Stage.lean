module

public import DCH.Unified.Merger.SiteWorklist.Batch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklist
open PointerMachine HeapFrame DCH.Unified.JoinDelete CertRefine SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (physSplitter firstPtr lastPtr values)
open scoped Classical

namespace Stage
open Fusion DCH.Merger

abbrev Driver := Routine (Regs+2) 10
abbrev Registers := Store (Regs+2) 10
abbrev Op := Step (Regs+2) 10
def localReg (i : Fin 48) := Fin.castAdd 2 (bank i)
def parked (i : Fin 2) := Fin.natAdd Regs i
def chain (p q : Driver) : Driver := .seq (localReg 33) p q
def park : Op := .seq (.copy (parked 0) (localReg 32)) (.copy (localReg 34) (parked 0))
def start : Op := .seq (.copy (parked 1) (localReg 35)) (.clear (localReg 33))

def runFusion := chain (park.toRoutine (localReg 33))
  ((embed Fusion.routine).bank 2)
def attach := chain (start.toRoutine (localReg 33)) ((embed Packet.loop).bank 2)

variable {s : Memory} {f g : Rows 10} {w v : Word} {xs : List Site}
    {S T : Finset Point} {H : Finset Shortcut} {bs : List (SiteBand S T H)}

private theorem apart (i : Fin 2) (j : Fin Regs) : Fin.natAdd Regs i ≠ Fin.castAdd 2 j := by
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

theorem park_runs :
    (park.toRoutine (localReg 33)).Runs (s.extend ![w,v])
      ((s.put (bank 32) w).extend ![(view s).reg 34,v]) 3 s.size := by
  apply (Step.sound _ _ ?_).1
  simp [park,Step.exec,Store.put,Store.extend,parked,localReg]
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [Function.update_apply]
    simp [Ne.symm (apart _ _)]
  fin_cases j <;> simp [view,RegisterMap.gather,apart]

theorem start_runs :
    (start.toRoutine (localReg 33)).Runs (s.extend ![w,v])
      (((s.put (bank 35) v).put (bank 33) .nil).extend ![w,v]) 3 s.size := by
  apply (Step.sound _ _ ?_).1
  simp [start,Step.exec,Store.put,Store.extend,parked,localReg]
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [Function.update_apply]
  simp [apart]

def fuseFee (n : ℕ) := (Fusion.fold.cost+2)*n+9
def attachFee (n : ℕ) := (Packet.step.cost+2)*n+5

theorem fusion_runs (c : Codec S T H) (input : Link f w (bs.map c.pack).reverse s.heap) :
    ∃ t : Memory, runFusion.Runs (s.extend ![w,v]) (t.extend ![(view s).reg 34,v])
      (fuseFee bs.length) s.size ∧ (view t).reg 32 = .nil ∧
      Link f ((view t).reg 34) ((SiteBand.fuse bs).map c.pack) t.heap := by
  let u := s.put (bank 32) w
  have e : (view u).reg 32 = w := by simp [u,view,RegisterMap.gather,Store.put]
  obtain ⟨y,go,empty,post⟩ := Fusion.routine_runs (s:=view u) (bs:=bs) c
    (by rw [e];exact input)
  obtain ⟨t,run,eq⟩ := embed_runs (s:=u) go
  subst y
  have sz : (view u).size = s.size := rfl
  exact ⟨t,(Routine.seq_runs (localReg 33) park_runs
    (Routine.bank_runs _ ![(view s).reg 34,v] run)).mono (by unfold fuseFee;omega) (by omega),empty,post⟩

theorem attach_runs {bs : List Span} (packets : WorklistRep f v xs g)
    (input : Link g ((view s).reg 34) bs s.heap) (empty : (view s).reg 32 = .nil)
    (len : xs.length = bs.length) :
    ∃ (t : Memory) (jobs : List Site), attach.Runs (s.extend ![w,v]) (t.extend ![w,v])
      (attachFee xs.length) s.size ∧ Packet.Attached xs bs jobs ∧
      WorklistRep f ((view t).reg 32) jobs.reverse t.heap := by
  let u := (s.put (bank 35) v).put (bank 33) .nil
  have queue : Packet.Queue f (view u) xs bs [] := by
    have eq (i : Fin 48) : (view u).reg i =
        if i = 33 then .nil else if i = 35 then v else (view s).reg i := by
      simp [view,RegisterMap.gather,u,Store.put,Function.update_apply]
    refine ⟨by simp [eq],f,g,by rw [eq];simp +decide [empty];exact .nil,?_,?_⟩
    · simpa +decide [eq] using packets
    simp +decide [eq];exact input
  obtain ⟨y,jobs,go,a,post⟩ := Packet.loop_runs queue len
  obtain ⟨t,run,e⟩ := embed_runs (s:=u) go
  subst y
  rw [List.append_nil] at post
  have sz : (view u).size = s.size := rfl
  exact ⟨t,jobs,(Routine.seq_runs (localReg 33) start_runs
    (Routine.bank_runs _ ![w,v] run)).mono (by unfold attachFee;omega) (by omega),a,post⟩

end Stage

end DCH.Unified.Merger.SiteWorklist
