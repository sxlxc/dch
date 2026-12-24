module

public import DCH.Merger.Machine.ReplaceInside
public import DCH.Merger.Machine.ReplaceSeparatedResult

/-! The caller pays for walking the input list and installing each base and list link. The returned packet is equal to the one delivered to the ordinary two-port interface. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)

variable {s : SourceImage I} {u : Slab I d} {reuse : Point→Option ℕ}
variable {x : Opened s u p L} {r : RepairTrace x} {csp handle : ℕ}

variable {X : Finset Point}

namespace Metered

/-- Allocate a record and install its two fields. Surplus fields start null. -/
def pair (P : Program) (s : P.machine.State) (a b : Word) : TimeM ℕ (P.machine.State × Word) := do
  TimeM.tick 3
  pure (P.allocPair s a b)

def base (P : Program) (s : P.machine.State) (p : Point) : Option ℕ → TimeM ℕ (P.machine.State × ℕ)
  | none => do
    let z ← pair P s (.scalar p.1) (.scalar p.2)
    pure (z.1,s.fresh)
  | some i => pure (s,i)

/-- The tail call follows the packet convention in `Program.marshalUsing`.
Charge the null test, the two link reads, payload reads, base tag and stack push/pop. -/
def marshal (P : Program) (s : P.machine.State) (reuse : Point→Option ℕ) : List Point → TimeM ℕ (Packet P)
  | [] => do
    TimeM.tick 1
    pure ⟨s,.nil,[]⟩
  | q::qs => do
    TimeM.tick 9
    let tail ← marshal P s reuse qs
    let b ← base P tail.state q (reuse q)
    let link ← pair P b.1 (.ptr b.2) tail.head
    pure ⟨link.1,link.2,(q,b.2)::tail.bases⟩

theorem marshal_spec (P : Program) (s : P.machine.State) (reuse : Point→Option ℕ) (L : List Point) :
    (marshal P s reuse L).ret=P.marshalUsing s reuse L ∧ (marshal P s reuse L).time≤15*L.length+1 := by
  induction L with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons q qs ih =>
    cases hit : reuse q <;>
      simp only [marshal,Program.marshalUsing,TimeM.ret_bind,TimeM.ret_pure,TimeM.time_bind,
        TimeM.time_tick,TimeM.time_pure,ih.1,hit,base,pair,List.length_cons] <;>
      exact ⟨trivial,by omega⟩

def entry (h : Storage) (d : Bool) (handle : ℕ) (L : List Point) (reuse : Point→Option ℕ) : TimeM ℕ Mem := do
  let P := interface (sourceEntry d)
  let packet ← marshal P (sourceState h d) reuse L
  TimeM.tick 2
  let t := P.start packet.state (sourceEntry d).first (.ptr handle) packet.head
  pure ⟨t.reg,t.heap⟩

theorem entry_spec (h : Storage) (d : Bool) (handle : ℕ) (L : List Point) (reuse : Point→Option ℕ) :
    (entry h d handle L reuse).ret=entryStore (sourceEntry d) (sourceState h d) handle L reuse ∧
    (entry h d handle L reuse).time≤15*L.length+3 := by
  obtain ⟨eq,bound⟩ := marshal_spec (interface (sourceEntry d)) (sourceState h d) reuse L
  simp only [entry,entryStore,TimeM.ret_bind,TimeM.ret_pure,TimeM.time_bind,TimeM.time_tick,TimeM.time_pure,eq]
  exact ⟨trivial,by omega⟩

end Metered

end DCH.Merger.Physical.PaperReplace
