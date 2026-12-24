module
public import DCH.Unified.Merger.PhysMergerFinal.Decode.Order
import Mathlib.Tactic

/-! A concrete tape of linked headers, with one record per turn and one
flagged header for each retained reverse site. -/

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

def start : List Signal → Word → Word
  | [], w => w
  | o :: _, _ => .ptr o.addr

def Tape (g : Heap) (p : Word) : List Signal → Prop
  | [] => True
  | a :: ds => g.lookup a.addr = some (a.row (start ds p)) ∧ Tape g p ds

theorem start_append (ds es : List Signal) (p : Word) :
    start (ds ++ es) p = start ds (start es p) := by cases ds <;> rfl

theorem start_turn (os : List Op) (p : Word) :
    start (os.map Signal.turn) p = top os p := by cases os <;> rfl

theorem Reads.tape (r : Reads g p os) : Tape g p (os.map Signal.turn) := by
  induction os with
  | nil => trivial
  | cons o os ih =>
    refine ⟨?_,ih r.2⟩
    rw [start_turn]
    exact r.1

theorem Tape.append (r : Tape g (start es p) ds) (s : Tape g p es) :
    Tape g p (ds ++ es) := by
  induction ds with
  | nil => exact s
  | cons d ds ih =>
    refine ⟨?_,ih r.2⟩
    change g.lookup d.addr = some (d.row (start (ds ++ es) p))
    rw [start_append];exact r.1

theorem Tape.move (r : Tape g p ds)
    (same : ∀ i ∈ ds.map Signal.addr, h.lookup i = g.lookup i) : Tape h p ds := by
  induction ds with
  | nil => trivial
  | cons d ds ih =>
    exact ⟨(same _ List.mem_cons_self).trans r.1,ih r.2 (fun _ m => same _ (.tail _ m))⟩

theorem Tape.mono (r : Tape g p ds)
    (sub : CertRefine.Seed.Contains g h) : Tape h p ds := by
  induction ds with
  | nil => trivial
  | cons d ds ih => exact ⟨sub _ _ r.1,ih r.2⟩

def Signal.spare : Signal → Option ℕ
  | .prior _ => none
  | .turn o => o.spare

def Signal.parked : Signal → Option SiteData
  | .prior _ => none
  | .turn o => o.parked

structure Segment (g : Heap) (p q : Word) (ds : List Signal) (ids : List ℕ) : Prop where
  tape : Tape g p ds
  top : q = start ds p
  distinct : (ds.map Signal.addr).Nodup
  inside : ds.map Signal.addr ⊆ ids

variable {ids rest : List ℕ} {w : Word}
theorem Segment.move (a : Segment g p q ds ids) (same : ∀ i ∈ ids, h.lookup i = g.lookup i) :
    Segment h p q ds ids :=
  ⟨a.tape.move (fun _ m => same _ (a.inside m)),a.top,a.distinct,a.inside⟩

theorem Segment.append (a : Segment g p q ds ids) (b : Segment h q w es rest)
    (inc : CertRefine.Seed.Contains g h) (disj : (rest ++ ids).Nodup) :
    Segment h p w (es ++ ds) (rest ++ ids) := by
  refine ⟨Tape.append (a.top ▸ b.tape) (a.tape.mono inc),?_,?_,?_⟩
  · rw [start_append,←a.top,b.top]
  · rw [List.map_append]
    exact List.nodup_append.mpr ⟨b.distinct,a.distinct,fun _ m _ n =>
      (List.nodup_append.mp disj).2.2 _ (b.inside m) _ (a.inside n)⟩
  rw [List.map_append]
  intro x m
  exact List.mem_append.mpr ((List.mem_append.mp m).imp (fun n => b.inside n) (fun n => a.inside n))


end DCH.Unified.Merger.PhysMergerFinal.Start.Decode
