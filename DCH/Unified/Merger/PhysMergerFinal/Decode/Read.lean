module
public import DCH.Unified.Merger.PhysMergerFinal.Decode.Invert
import Mathlib.Tactic

/-! Read the current instruction and the two stack heads with their tails.
Leaves have site flags. A zero descriptor address identifies the selected
marker among the binary turns. -/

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

def header : Cmd := .seqList [
  .read cur 1 afterTurn, .read cur 6 flag, .read cur 2 kind]

def peek : Cmd := .seqList [
  .read highHead 8 lowHead, .read highHead 9 highTip,
  .read lowHead 8 parentHead, .read lowHead 9 lowTip]

def roll (n : Reg) : Cmd := .seq (.copy n highHead) (.copy afterTurn cur)

def binary : Cmd := .seq peek (.ifEq kind zero
  (.seq select (roll highHead)) (.seq invert (roll lowHead)))

def turn : Cmd := .seq header (.ifEq flag zero binary (.seq leaf (roll cur)))

theorem Signal.next (o : Signal) (w : Word) : o.row w 1 = w := by
  cases o with
  | prior => rfl
  | turn op => cases op <;> rfl

theorem header_exec (pos : s.reg cur = .ptr o.addr) (rd : s.heap.lookup o.addr = some (o.row p)) :
    ∃ t, header.exec s = some t ∧ t.heap = s.heap ∧ saved t = saved s ∧
      t.reg highHead = s.reg highHead ∧ t.reg afterTurn = p ∧ t.reg flag = o.row p 6 ∧
      t.reg kind = o.row p 2 := by
  let t := ((s.put afterTurn p).put flag (o.row p 6)).put kind (o.row p 2)
  refine ⟨t,?_,rfl,?_,?_⟩
  · simp +decide [header,Step.seqList,Step.exec,Store.put,t,pos,rd,Signal.next]
  · funext i
    simp [reg_saved,t,Store.put,afterTurn,flag,kind,apart]
  simp +decide [t,Store.put]

theorem peek_exec (xs : Chunk s.heap (start es .nil) ds) (ys : Chunk s.heap w es)
    (pos : s.reg highHead = start ds .nil) :
    ∃ t, peek.exec s = some t ∧ t.heap = s.heap ∧ saved t = saved s ∧
      t.reg highHead = start ds .nil ∧ t.reg highTip = tip ds ∧
      t.reg lowHead = start es .nil ∧ t.reg lowTip = tip es ∧
      t.reg parentHead = w ∧ t.reg afterTurn = s.reg afterTurn ∧ t.reg kind = s.reg kind := by
  cases ds with
  | nil => exact xs.elim
  | cons a ds =>
    cases es with
    | nil => exact ys.elim
    | cons b es =>
      let t := (((s.put lowHead (.ptr b.addr)).put highTip (tip (a::ds))).put parentHead w).put lowTip
        (tip (b::es))
      change s.reg highHead = .ptr a.addr at pos
      refine ⟨t,?_,rfl,?_,?_⟩
      · simp +decide [peek,Step.seqList,Step.exec,Store.put,t,pos,xs.1,ys.1,tag,start]
      · funext i
        simp [reg_saved,t,Store.put,lowHead,highTip,parentHead,lowTip,apart]
      simp +decide [t,Store.put,pos,start]

theorem roll_exec (s : State) (n : Reg) :
    ∃ t, (roll n).exec s = some t ∧ t.heap = s.heap ∧ t.reg highHead = s.reg n ∧
      saved t = Function.update (saved s) (arg 3) (s.reg afterTurn) := by
  let t := (s.put highHead (s.reg n)).put cur (s.reg afterTurn)
  refine ⟨t,?_,rfl,?_,?_⟩
  · simp +decide [roll,Step.exec,t,Store.put]
  · simp +decide [t,Store.put]
  funext i
  by_cases eq : i = arg 3
  · subst i;simp [reg_saved,t,Store.put,cur]
  simp only [reg_saved,t,Store.put,cur,highHead,Function.update_of_ne eq,
    Function.update_of_ne (slots_ne (Fin.val_ne_of_ne eq)),Function.update_of_ne (apart _ _)]


end DCH.Unified.Merger.PhysMergerFinal.Start.Decode
