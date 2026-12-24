module
public import DCH.Unified.Merger.PhysMergerFinal.WireToBack.InputBanks
public import DCH.Unified.Merger.PhysMergerFinal.WireToBack.Payment
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.WireToBack
open PointerMachine DCH.Merger DisjointCore DisjointCoreBack SpineBack
open BackChain (BackChainWidth Preparation prepWork legacyLoadWork)
open BackPrep (FreshSites)
open CrossingWire (WireStore Item sideSites)
open GuardWindowBridge.Schedule (Event)
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name)

variable {d : Directory} {root : ℕ} {I J : Inputs} {K G : Finset Point}
  {side flip : Bool} {q : Point} {L : List Point} {u u' : Name}
  {k workFront workTP : ℕ} {f : Heap} {w : SpineBack.Window} {es : List Event} {t : WireStore} {ps : List Item}

/-- The continuation describes the post-wire heap and the producer banks
already present at entry. Every port in `wireRoutes` is supplied by the copies. -/
structure Continuation (d : Directory) (root : ℕ) (I : Inputs) (K : Finset Point)
    (side : Bool) (q : Point) (L : List Point) (J : Inputs) (G : Finset Point) (flip : Bool)
    (u u' : Name) (k workFront workTP : ℕ) (f : Heap) (w : SpineBack.Window) (es : List Event)
    (t : WireStore) (ps : List Item) (back : Fin BackChainWidth → Word) where
  p : Plan
  events : p.events = es
  prepRegs : Fin 16 → Word
  left : Preparation 6 false ⟨prepRegs,t.heap⟩
  right : Preparation 7 true ⟨prepRegs,left.output.heap⟩
  leftPlan : left.plan = p.left
  rightPlan : right.plan = p.right
  west : FreshSites p.west
  east : FreshSites p.east
  westOrder : west.crossing = (sideSites ps false).map SiteData.addr
  eastOrder : east.crossing = (sideSites ps true).map SiteData.addr
  westReady : west.Ready right.output.heap
  eastReady : east.Ready (west.link right.output.heap)
  staged : BackPrep.siteLinkHeap west east right.output.heap = p.start.heap
  phaseExtra : ℕ := 0
  spine : SpineBackInput d root I K side q L J G flip u u' k workFront (workTP + phaseExtra) p f w
  regs : Fin R_core → Word
  dst : Destinations
  preloaded : ∀ i, (∀ pair ∈ wireRoutes, pair.1 ≠ i) → back i =
    (legacyBackInput (w:=w) left right spine.saved west east regs dst).reg i

private theorem assignments_boxes {x : Data} {h : Heap} {js : List Job} {es : List Event}
    (assignments : Assignments x h js es) : js.map Job.box = dividers es := by
  induction js generalizing es with
  | nil => cases es <;> first | rfl | exact assignments.elim
  | cons j js ih =>
    cases es with
    | nil => exact assignments.elim
    | cons e es => exact congrArg₂ List.cons assignments.1.box (ih assignments.2)

variable {back : Fin BackChainWidth → Word}

private theorem saved_cast {phase phase' : ℕ} {p : Plan} (eq : phase = phase')
    (a : SpineBackInput d root I K side q L J G flip u u' k workFront phase p f w) :
    (eq ▸ a : SpineBackInput d root I K side q L J G flip u u' k workFront phase' p f w).saved =
      a.saved := by
  cases eq
  rfl

/-- Add the measured post-wire overhead to the continuation's existing fee
certificate. The main run reports the bound at this increased phase budget. -/
def Continuation.chargeWirePrepLoad
    (a : Continuation d root I K side q L J G flip u u' k workFront workTP f w es t ps back)
    (slack : WirePrepLoadAllowance a.spine) :
    Continuation d root I K side q L J G flip u u' k workFront workTP f w es t ps back :=
  let extra := wireCost es + routeCost + prepWork a.left a.right + legacyLoadWork
  { a with
    phaseExtra := a.phaseExtra + extra
    spine := Nat.add_assoc workTP a.phaseExtra extra ▸
      withWirePrepLoad a.left a.right a.events a.leftPlan a.rightPlan a.spine slack
    preloaded := by
      rw [show (Nat.add_assoc workTP a.phaseExtra extra ▸
        withWirePrepLoad a.left a.right a.events a.leftPlan a.rightPlan a.spine slack :
          SpineBackInput d root I K side q L J G flip u u' k workFront
            (workTP + (a.phaseExtra + extra)) a.p f w).saved = a.spine.saved from
        saved_cast _ _]
      exact a.preloaded }

@[simp] theorem Continuation.chargeWirePrepLoad_phaseExtra
    (a : Continuation d root I K side q L J G flip u u' k workFront workTP f w es t ps back)
    (slack : WirePrepLoadAllowance a.spine) :
    (a.chargeWirePrepLoad slack).phaseExtra =
      a.phaseExtra + (wireCost es + routeCost + prepWork a.left a.right + legacyLoadWork) := rfl

theorem Continuation.boxes (a : Continuation d root I K side q L J G flip u u' k workFront workTP
    f w es t ps back) {d0 f0 d' c} (out : CrossingWire.Output t es d0 f0 d' c ps) :
    a.p.jobs.map Job.box = CrossingWire.boxIds ps := by
  rw [assignments_boxes a.spine.wire.assignments,a.events,CrossingWire.boxIds_eq,out.originals.1]

end DCH.Unified.Merger.PhysMergerFinal.WireToBack
