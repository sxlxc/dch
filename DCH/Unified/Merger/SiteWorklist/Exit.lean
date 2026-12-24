module

public import DCH.Unified.Merger.SiteWorklist.Establish
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklist
open PointerMachine HeapFrame DCH.Unified.JoinDelete CertRefine SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (physSplitter firstPtr lastPtr values)
open scoped Classical

namespace Ray

def establishCode (b : Bool) : Machine := seq (embed ((prepare b).toRoutine 33))
  (seq ((scan b).bank 16) (embed ((adjust b).toRoutine 33)))

variable {x : Site} {e : Exit} {s : Memory}

theorem establish_runs (ld : Loaded (view s) x.cell) (a : e.Stored s.heap x) :
    ∃ t, (establishCode e.back).Runs s t (fee*e.charge+19) s.size ∧
      t.heap = s.heap ∧ Loaded (view t) (e.update x).cell ∧
      (view t).reg 33 = (view s).reg 33 ∧ (view t).reg 34 = (view s).reg 34 := by
  obtain ⟨cur,ch,i,r,j,u,ptr,lk,_,next,stop,line,est,_⟩ := a
  let z := (((((((view s).put 1 (front e.stop e.chain)).put 3 .nil).put 4
    (r (face e.back))).put 5 e.stop).put 6 e.established).put 27 .nil).put 29 (.scalar 1)
  have bd : (view s).reg (boundReg e.back) = .ptr i := by
    cases h : e.back <;> simp [h] at ptr <;> simp [boundReg,ld.left,ld.right,ptr]
  have cr : (view s).reg (endReg e.back) = front e.stop e.chain := by
    cases h : e.back <;> simp [h] at cur <;> simp [endReg,ld.head,ld.tail,cur]
  have ev : (prepare e.back).exec (view s) = some z := by
    cases b : e.back <;> simp +decide [b,boundReg,endReg] at bd cr <;>
      simp +decide [prepare,Step.seqList,Step.exec,Store.put,z,boundReg,endReg,b,cr,bd,
        show (view s).heap = s.heap from rfl,lk,next,stop,est]
  have prep : ((prepare e.back).toRoutine 33).Runs (view s) z 13 s.size := (Step.sound _ _ ev).1
  obtain ⟨v,go,eq⟩ := embed_runs (s:=s) prep
  have h : (low (view v)).heap = s.heap := congrArg Store.heap eq
  have p : (low (view v)).reg 1 = front e.stop e.chain := by rw [eq];rfl
  have ln : MergerReplace.Probe.Line (low (view v)).heap ((low (view v)).reg 4) e.ray := by
    rw [eq];exact line
  obtain ⟨y,run,⟨heap,k⟩,out,_,_⟩ := scan_runs (s:=low (view v)) (h.symm ▸ ch) p ln
    (by rw [eq];rfl) (by rw [eq];rfl) (by rw [eq];exact Word.noConfusion)
  obtain ⟨m,call,lo,hi⟩ := lift_runs (s:=v) run
  let t := ((view m).put (endReg e.back) (front e.stop e.remaining)).put
    (boundReg e.back) e.established
  have first : (view m).reg 1 = front e.stop e.remaining := by
    change (low (view m)).reg 1 = _
    rw [lo];exact out
  have keep (i : Fin 32) (a : i ≠ 1) (b : i ≠ 2) (c : i ≠ 3) (d : i ≠ 29) :
      (low (view m)).reg i = (low z).reg i := by rw [lo,k i a b c d,eq]
  have word : (view m).reg 6 = e.established := keep 6 (by decide) (by decide) (by decide) (by decide)
  have write : (adjust e.back).exec (view m) = some t := by
    cases b : e.back <;> simp +decide [adjust,Step.exec,Store.put,t,first,word,endReg,boundReg,b]
  have fin : ((adjust e.back).toRoutine 33).Runs (view m) t 3 (view m).size :=
    (Step.sound _ _ write).1
  obtain ⟨w,last,ew⟩ := embed_runs (s:=m) fin
  have hm : (view m).heap = s.heap := (congrArg Store.heap lo).trans (heap.trans h)
  have sz : (view m).size = s.size := congrArg (fun f : Rows 10 => f.keys.card) hm
  have sz' : (low (view v)).size = s.size := congrArg (fun f : Rows 10 => f.keys.card) h
  refine ⟨w,(Routine.seq_runs (bank 33) go (Routine.seq_runs (bank 33) call last)).mono
    (by unfold Exit.charge Exit.remaining;omega) (by omega),(congrArg Store.heap ew).trans hm,?_⟩
  have high (i) (l : 32 ≤ Fin.val i) : (view m).reg i = z.reg i := by rw [hi i l,eq]
  have r₀ : (view m).reg 0 = x.cell.splitterHandle := (keep 0 (by decide) (by decide)
    (by decide) (by decide)).trans ld.root
  have r₁ : (view m).reg 24 = x.cell.first := (keep 24 (by decide) (by decide)
    (by decide) (by decide)).trans ld.first
  have r₂ : (view m).reg 25 = x.cell.last := (keep 25 (by decide) (by decide)
    (by decide) (by decide)).trans ld.last
  rw [ew]
  cases b : e.back <;> refine ⟨?_,?_,?_⟩
  all_goals try constructor
  all_goals simp +decide [Exit.update,t,b,boundReg,endReg,Store.put,high,z,r₀,r₁,r₂,
    ld.left,ld.right,ld.next,ld.head,ld.tail,ld.polarity,ld.mode]

end Ray

end DCH.Unified.Merger.SiteWorklist
