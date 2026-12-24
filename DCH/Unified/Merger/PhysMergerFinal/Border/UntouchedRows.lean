module
public import DCH.Unified.Merger.PhysMergerFinal.Border.Untouched
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Border
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion Refine Start.Decode
open GuardWindowBridge Schedule
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params}
  {W : EdgeWindows S (discretize T H)}
  {p q : SiteEnd S T H} {s : PayloadState S} {j : Refine.Job S T H} {tab : CandidateTable S}
  {os out : List Op} {rs : List (Report S T H)} {bs : List (StoredBand S T H)}
  {es : List (PhaseEvent S T H)} {zs : List SiteData} {events : List Event}


open Start
open MergerCharges CertRefine
variable {x : Data} {sd : Bool} {h base : Heap} {loc : Point → Loc}
  {v t : State} {m B limit k : ℕ} {a b : Contact.Bank} {z : Forward.Aux} {r : Forward.Scratch}

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {name : Name}
  {side flip : Bool} {pt : Point} {xs : List Point} {old f : Heap} {src out : Start.Memory}
  {job : Work root I J K G name side flip pt xs old f src out}
open Launch (edited oldInner)

open Set
variable {u w lo hi : Loc} {g : Heap} {l d : BoundRec} {vs : List Loc}
  {handle : Word} {phi n : ℕ} {ys : List SiteData} {o : Forward.Memory}


open Historical Exchange
variable {V : Finset Point} {view : SpliceView} {left right : Point}
  {oldP oldQ : SiteEnd S V H} {ss : List SiteData}
local notation "Prior" => SiteEnd S V H


open GuardIndex ArchiveWindow
variable {oldA oldB : SiteEnd S V H} {all : Historical.Sites tab oldA oldB}
  {part : all.Local oldP oldQ}
  {R : Finset Shortcut} {oldTab : CandidateTable V}
  {prior : Opposite (K:=R) oldTab all.bands}
  {sites : Historical.Sites tab p q} {written : ℕ}
  {prefix_ middle suffix_ : List SiteData}


open Historical.ReverseWing
variable {a b : SiteEnd V S R} {i j : SiteEnd T S R} {dir : Bool}
  {rows : CandidateTable T}
local notation "away" => ReverseWing.Before (l:=left) (r:=right) (d:=dir)
local notation "Ar" => HeldSegment S R oldTab
local notation "Br" => HeldSegment S R rows

open Seeding
variable {os' : List (HeldSegment S R oldTab)} {ns : List (HeldSegment S R rows)}
def Off (left right : Point) (dir : Bool) (xs : List (HeldSegment S R oldTab)) :=
  ∀ m ∈ xs, Before (l:=left) (r:=right) (d:=dir) m.a.point.1 ∧
    Before (l:=left) (r:=right) (d:=dir) m.b.point.1

theorem bounds {bands : List (SiteBand S V H)} (op : Opposite (K:=R) oldTab bands)
    (m : Ar) (mem : m ∈ op.blocks) :
    SiteEnd.equality m.a ∈ op.ends ∧ SiteEnd.equality m.b ∈ op.ends := by
  induction op with
  | done => contradiction
  | forward _ _ _ ih => exact ih mem
  | reverse e f v w _ _ c rest ih =>
    rcases List.mem_cons.mp mem with rfl|mem
    · exact ⟨Finset.mem_insert_self ..,Finset.mem_insert_of_mem (Finset.mem_insert_self ..)⟩
    have sub : rest.ends ⊆ insert (SiteEnd.equality v) (insert (SiteEnd.equality w)
        (c.ends ∪ rest.ends)) :=
      fun _ m => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ m))
    exact ⟨sub (ih mem).1,sub (ih mem).2⟩

theorem edges_off (cells : Historical.Sites tab oldP oldQ)
    (op : Opposite (K:=R) oldTab cells.bands) (lo : away oldP.point.1)
    (hi : away oldQ.point.1) : Off left right dir op.blocks := by
  intro m mem
  obtain ⟨a,b⟩ := bounds op m mem
  have between {x : ℝ} (m : x ∈ Icc oldP.point.1 oldQ.point.1) : away x := by
    cases dir
    · exact lt_of_le_of_lt m.2 hi
    exact lt_of_lt_of_le lo m.1
  exact ⟨between (cells.reverse_range op a),between (cells.reverse_range op b)⟩

theorem wing_records (wing : ReverseWing view V T left right dir) (far : Off left right dir os')
    (eq : ns.map HeldSegment.code = os'.map HeldSegment.code)
    (al : List.Forall₂ (History.Corresponds τ) (Seeding.records os') ss) :
    List.Forall₂ (History.Corresponds τ) (Seeding.records ns) ss := by
  induction os' generalizing ns ss with
  | nil =>
    cases ns with
    | nil => cases al; exact .nil
    | cons => contradiction
  | cons m ms ih =>
    cases ns with
    | nil => contradiction
    | cons n ns =>
      obtain ⟨first,more⟩ := List.cons.inj eq
      obtain ⟨lo,hi⟩ := far _ List.mem_cons_self
      change List.Forall₂ _ (stored m.cells ++ Seeding.records ms) _ at al
      obtain ⟨a,b,head,tail,rfl⟩ := split_rows al
      have token : tokens n.cells = tokens m.cells :=
        congrArg (fun z : ReverseCode => z.2.2) first
      exact joined_lists (wing_cells wing m.cells n.cells token lo hi head)
        (ih (fun y h => far y (.tail _ h)) more tail)

end DCH.Unified.Merger.PhysMergerFinal.Border
