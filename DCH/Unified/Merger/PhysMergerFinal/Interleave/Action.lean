module
public import DCH.Unified.Merger.PhysMergerFinal.Interleave.Emit
public import DCH.Unified.Merger.PhysMergerFinal.Refinement.Extra
import Mathlib.Tactic

/-! An old reverse site is already a chunk. An exhausted site emits a cut
record. A surviving site can contribute a flank on either side of its chunk. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Interleave
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open DCH.Unified.JoinDelete
open Fusion
open Decode (Signal Tape Stacked Grouped Traced)
open Reverse (Entry Sheet Links)
open Refinement (Arena active Extra Whole Mode Roles Contacts Identified description mode)
open Launch (Report oldInner edited family StageWidth BankSize)
open Refresh (Parcel Packet)
open CertRefine.Seed (Contains)
open Probe (Count pos)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory}
  {w : Work root I J K G u b flip p xs h f src out} {τ : Params}
  {x : Data} {sd : Bool} {base g : Heap} {r : Report} {tags : Roles}
  {d t v : Arena} {s : State} {i : Fin 24} {side : Bool}
  {ds : List Signal} {cs : List (List Signal)} {es ys : List Entry} {en : Entry}
  {k limit n : ℕ}
variable {A B bands : List (Band w τ)} {plans : List (Packet w τ)}
  {W : EdgeWindows (oldInner w τ) (discretize (edited w τ) (family w τ))}
  {rs : List (Refine.Report (oldInner w τ) (edited w τ) (family w τ))}
  {p₀ : Packet w τ}

open Refinement (half cuts half_runs cuts_runs)

def optional (i : Fin 24) (side on : Bool) : Code :=
  if on then half i side else .skip _ _

def action (i : Fin 24) : Mode → Code
  | .vacant => .skip _ _
  | .retired => cuts
  | .prior => pop
  | .visit west east => .seq guard (optional i false west)
      (.seq guard pop (optional i true east))

def turn (i : Fin 24) : Code := branch i (action i)

theorem flank_runs (known : Identified w τ r i side A)
    (book : Stored d r tags) (inc : Contains w.ext base)
    (live : Live w.data (!b) base d cs es) :
    Emits w τ base d es cs (optional i side (decide (A ≠ []))) 100 4 cs A := by
  rcases known with rfl|⟨e,X,look,rfl⟩
  · exact Emits.skip live _ _
  have sub : Contains w.ext d.heap := fun _ _ rd => live.rows.keep _ _ (inc _ _ rd)
  obtain ⟨t,en,run,add,fit⟩ := half_runs look book.report sub live.ptr X
  simp only [List.cons_ne_nil,ne_eq,not_false_eq_true,decide_true,optional,ite_true]
  refine ⟨t,[en],run,move_extra add,live.push add,.cons fit .nil,?_⟩
  cases side <;> cases fit <;> simp [List.filterMap_cons,Entry.stationary]

theorem probe_runs (known : Identified w τ r i false A ∧ Identified w τ r i true B)
    (book : Stored d r tags) (inc : Contains w.ext base)
    (live : Live w.data (!b) base d (ds::cs) es)
    (fits : List.Forall₂ (Reverse.Fits τ) bands.reverse (entries ds))
    (pick : mode r tags i = .visit (decide (A ≠ [])) (decide (B ≠ []))) :
    Emits w τ base d es (ds::cs) (turn i) 219 8 cs (A ++ bands ++ B) := by
  rw [List.append_assoc]
  apply Emits.branch (action i) book live.nil pick
  rw [action]
  apply Emits.seq (a:=114) (c:=4) (flank_runs known.1 book inc live)
  intro u head move ok
  apply Emits.seq (a:=100) (c:=4) (Emits.chunk ok fits)
  intro v head' step post
  exact flank_runs known.2 (book.move (move.trans step).bank) inc post

theorem previous_runs {z : SiteData} {l u : ℝ} (book : Stored d r tags)
    (live : Live w.data (!b) base d ([.prior z]::cs) es) (pick : mode r tags i = .prior) :
    Emits w τ base d es ([.prior z]::cs) (turn i) 219 8 cs [.reversed (.cut l) (.cut u)] := by
  apply Emits.branch (action i) book live.nil pick
  exact (Emits.chunk live (.cons .cuts .nil)).mono (by decide) (by decide)

theorem retired_runs {l u : ℝ} (book : Stored d r tags)
    (live : Live w.data (!b) base d cs es) (pick : mode r tags i = .retired) :
    Emits w τ base d es cs (turn i) 219 8 cs [.reversed (.cut l) (.cut u)] := by
  apply Emits.branch (action i) book live.nil pick
  obtain ⟨t,z,go,add⟩ := cuts_runs w.data (!b) live.ptr
  have step : Emits w τ base d es cs cuts 100 4 cs [.reversed (.cut l) (.cut u)] :=
    ⟨t,[.cuts z],go,move_extra add,live.push add,.cons .cuts .nil,by simp [List.filterMap_cons,Entry.stationary]⟩
  exact step.mono (by decide) (by decide)

theorem vacant_runs (book : Stored d r tags)
    (live : Live w.data (!b) base d cs es) (pick : mode r tags i = .vacant) :
    Emits w τ base d es cs (turn i) 219 8 cs [] := by
  apply Emits.branch (action i) book live.nil pick
  exact Emits.skip live _ _


end DCH.Unified.Merger.PhysMergerFinal.Start.Interleave
