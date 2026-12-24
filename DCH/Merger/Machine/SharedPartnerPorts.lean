module

public import DCH.Merger.Machine.SharedPartnerSplice
public import DCH.Merger.Machine.PaperSpliceCall
import Mathlib.Tactic

/-! Physical register adapter for mixed-source registration after Remove.
Register 170 holds the linked contact rows. The four bypass heads, both
equality addresses, the packet and the captured neighbors survive the pass. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SharedHandle.ContactPartners
open PointerMachine FingerTree.Code SourceSplice BridgeCode Alignment Creation Register Overlay
open scoped Classical

def enterContacts : Code := assignments [.copy 26 171,.copy 170 26,.clear 5,.constant 0 19]
def leaveContacts : Code := assign (.copy 171 26)
def classify : Routine R F := .seq 5 (enterContacts.code 5) (.seq 5 pass (leaveContacts.code 5))
def entered (s : Mem) := ((s.put 171 (s.reg 26)).put 26 (s.reg 170)).put 5 .nil |>.put 19 (.scalar 0)

def classifyTime (n : ℕ) := enterContacts.cost+1+(perRow*n+flag.cost+2+1+leaveContacts.cost)
def callerPorts : List Reg := [0,1,3,7,8,24,25,26,27,29,38,39,49,50,51]

theorem classify_packet (s : Mem) (xs other : List Cell) (blank : ∀q∈xs,read s.heap q.addr 5=some .nil)
    (rs : List Record) (v : SpliceView) {lo hi} (bd : Borders (entered s) v lo hi) (recs : Records s.heap rs)
    (stream : s.reg 170=nextAt (rs.map Prod.fst) .nil)
    {T U V : Finset Point} {H K : Finset Shortcut} (valid : v.Valid T U) (fresh : xs.map Cell.point=v.fresh)
    (sc : ∀k∈H,k.Local (upperClosure V) (upperClosure U)) (oc : ∀k∈K,k.Local (upperClosure U) (upperClosure V))
    (src : List Cell) (asc : src.map Cell.point=UpperChain U) (bsc : other.map Cell.point=UpperChain V)
    (real : LocalRows v (rs.map Prod.snd) U V H K src other)
    (sub : ∀q∈xs,q∈src) (nd : (src.map Cell.addr).Nodup) :
    ∃ t,classify.Runs s t (classifyTime rs.length) s.size ∧
      Patch s.heap t.heap (xs.map Cell.addr) ∧ t.heap.keys=s.heap.keys ∧
      (∀q∈xs,read t.heap q.addr 5=some (ptr ((Partners.partner q.point other).map Cell.addr))) ∧
      ∀i∈callerPorts,t.reg i=s.reg i := by
  let a := entered s
  have initial : enterContacts.exec s=some a := rfl
  have stream' : a.reg 26=nextAt (rs.map Prod.fst) .nil := stream
  obtain ⟨u,run,patch,keys,marks,kept⟩ := mark_packet a xs other blank rs v bd recs stream' rfl
    valid fresh sc oc src asc bsc real sub nd
  let t := u.put 26 (u.reg 171)
  have leave : leaveContacts.exec u=some t := rfl
  have total := Routine.seq_runs 5 (enterContacts.sound 5 initial).1 (Routine.seq_runs 5 run (leaveContacts.sound 5 leave).1)
  have size : u.size=s.size := congrArg Finset.card keys
  have ports (i : Reg) (m : i∈callerPorts) : t.reg i=s.reg i := by
    by_cases home : i=26
    · subst i;change (u.put 26 (u.reg 171)).reg 26=_
      simpa [a,entered,Store.put,Function.update] using kept 171 (by decide)
    have both : preserved i ∧ i≠19 ∧ i≠5 ∧ i≠171 := by
      simp only [callerPorts,List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | contradiction | decide
    obtain ⟨good,spare⟩ := both
    simpa [t,Store.put,home] using (kept i good).trans (by simp [a,entered,Store.put,home,spare])
  exact ⟨t,total.mono le_rfl (by change max s.size (max s.size u.size)≤_;rw [size];simp),patch,keys,marks,ports⟩

end DCH.Merger.Physical.SharedHandle.ContactPartners
