module
public import DCH.Unified.Merger.PhysMergerFinal.Decode.Forest
public import DCH.Unified.Merger.TwoPhaseEngine.CellBands
public import DCH.Unified.Merger.TwoPhaseEngine.BandTurns
import Mathlib.Tactic

/-! The stack language has two binary operations. A selected pivot visits
east first. An inverted pivot visits west first and provides its own row
between the answers. The decoder makes no coordinate comparisons. -/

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

/-- One saved site outside a probe is a leaf, even though its body is
already a reverse job. Field seven distinguishes it from a binary turn. -/
inductive Signal
  | prior (z : SiteData)
  | turn (o : Op)

def Signal.addr : Signal → ℕ
  | .prior z => z.addr
  | .turn o => o.addr

def Signal.row : Signal → Word → Row
  | .prior z, w => siteRow z .nil w (.ptr z.addr)
  | .turn o, w => o.row w

def step : Signal → List (List Signal) → Option (List (List Signal))
  | .prior z, s => some ([.prior z] :: s)
  | .turn (.pause z p), s => some ([.turn (.pause z p)] :: s)
  | .turn (.select _), r :: l :: s => some ((r ++ l) :: s)
  | .turn (.invert d), l :: r :: s => some ((r ++ .turn (.invert d) :: l) :: s)
  | _, _ => none

def decode : List Signal → List (List Signal) → Option (List (List Signal))
  | [], s => some s
  | o :: os, s => (step o s).bind (decode os)

theorem decode_append (a b : List Signal) (s : List (List Signal)) :
    decode (a ++ b) s = (decode a s).bind (decode b) := by
  induction a generalizing s with
  | nil => rfl
  | cons o os ih =>
    simp only [List.cons_append,decode]
    cases step o s with
    | none => rfl
    | some => exact ih _

theorem Order.decode_to (ok : Order τ os bs xs) (s : List (List Signal)) :
    decode (os.map Signal.turn) s = some (xs.map Signal.turn::s) := by
  induction ok generalizing s with
  | pause => rfl
  | select _ _ ihl ihr =>
    simp only [List.map_append,decode_append,ihl,Option.bind_some,ihr]
    rfl
  | invert _ _ _ ihl ihr =>
    simp only [List.map_append,decode_append,ihr,Option.bind_some,ihl]
    rfl

def Relates (τ : Params) : StoredBand S T H → Op → Prop
  | b, .pause z _ => Matches τ b z
  | .inverted e f, .invert d => Seal τ e f d
  | _, _ => False

theorem Order.relates (ok : Order τ os bs xs) : List.Forall₂ (Relates τ) bs.reverse xs := by
  induction ok with
  | pause ok => exact .cons ok .nil
  | select _ _ ihl ihr =>
    rw [List.reverse_append];exact List.rel_append ihr ihl
  | invert proof _ _ ihl ihr =>
    rw [List.reverse_append,List.reverse_cons,List.append_assoc]
    exact List.rel_append ihr (.cons proof ihl)

def Binds (τ : Params) : SiteBand S T H → Op → Prop
  | b, .pause z _ => Second.Plain τ b z
  | .reversed (.equality e) (.equality f), .invert d => Seal τ e f d
  | _, _ => False

theorem Order.binds (ok : Order τ os bs xs) :
    List.Forall₂ (Binds τ) (CellTrace.bands bs).reverse xs := by
  have rel := ok.relates
  unfold CellTrace.bands
  rw [←List.map_reverse,←List.map_reverse,←List.map_reverse]
  generalize bs.reverse = ys at *
  clear ok
  induction rel with
  | nil => exact .nil
  | @cons b o _ _ h _ ih =>
    refine .cons ?_ ih
    cases b <;> cases o <;> simp [Relates,Matches,StoredBand.band,SiteBand.normalize,Binds,Second.Plain] at h ⊢
    exact ⟨h.2.2.2.1,h.1,h.2.1⟩
    exact h


end DCH.Unified.Merger.PhysMergerFinal.Start.Decode
