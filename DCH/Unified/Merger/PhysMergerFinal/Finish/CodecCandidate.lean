module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecBrackets
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecHandoff
import Mathlib.Tactic

/-! Propose the post-edit certificate on the exact heap obtained by the machine. Only the two damaged crossing records can change inside the archive. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

open DisjointCoreFront SpineFront CutList
variable {b flip : Bool} {a : Anchors} {J : Inputs} {G : Finset Point}
  {lo hi : Loc} {pkt : List Point} {y : Data} {τ : Params}

open ArchivePath TaggedLane
variable {start : State} {owner : TaggedPoint → Word}

open DCH.JoinDelete.Physical (Directory)
open SymbolicApply
variable {D : Directory}

open Extract
variable {p : Point} {k : ℕ}

variable {idx : IncidentRec} {base outer extra patch z : Heap} {tab : IncidentTable}
  {s t : Full} {e : Option Endpoints}

open Set Overlay
variable {S T : Finset Point} {o : OwnerRec} {z₀ : SiteData}

open DisjointCoreCreate.Bridge (Consecutive from_adjacent)
variable {A B : Inputs} {q : Point}

open Start.Bridge
open SymbolicBridgeSearch (SymSep SymSepRow)
open DisjointCoreBack LocalSearch GuardWindowBridge Schedule
open CertRefine.Seed (Contains)
variable {pool : Finset Point} {item : Event} {m n : Mem}

open GuardWindow MergerBands DCH.Merger.Physical
open GuardWindow.Queue (Sound Ticket contact)
variable {answer : SearchResult} {qry : Update.Query}

variable {t : Device} {src dst : Loc}

variable {done_ : Heap}

open Crossing
variable {k₁ k₂ : ℕ} {s t : Whole}

variable {win : Hull.Window} {ll rr : Option Refit}

open TieBookWrapper (values delivered)
variable {u' : Name} {edgeList : List Hull.Edge}

open TwoPhaseEngine
variable {q : Heap}

variable {nextData : Data}
  (w : Repaired root I J K G u b p pkt h g f s t x y a lo hi vs done_ k₁ k₂ ll rr win)

def amend (r : Option Refit) (o : OwnerRec) :=
  match r with
  | none => o
  | some z => if o = z.old then z.result else o

def reowner (l r : Option Refit) (o : OwnerRec) := amend r (amend l o)

def revise (l r : Option Refit) (s : SiteData) : SiteData :=
  { s with owner := s.owner.map (reowner l r) }

def candidate (x y : Data) (l r : Option Refit) (stream : List Loc) : Data :=
  { x with
    lane := y.lane
    archive := fun d => (x.archive d).map (revise l r)
    presentation := some (fun d => (x.serial d).map (revise l r))
    cuts := y.cuts
    hull := stream
    jump := y.jump }

theorem candidate_serial (d : Bool) {stream : List Loc} :
    (candidate x y ll rr stream).serial d = (x.serial d).map (revise ll rr) := by
  rw [Data.serial]
  exact ite_eq_left ((x.serial_perm d).map (revise ll rr))

theorem amend_addr (r : Option Refit) (o : OwnerRec) : (amend r o).addr = o.addr := by
  cases r with
  | none => rfl
  | some z => by_cases h : o = z.old <;> simp [amend,h,Refit.result,reassigned]

theorem reowner_addr (l r : Option Refit) (o : OwnerRec) : (reowner l r o).addr = o.addr :=
  (amend_addr ..).trans (amend_addr ..)

theorem revise_plain (l r : Option Refit) (s : SiteData) (plain : s.owner = none) :
    revise l r s = s := by
  have e : s.owner.map (reowner l r) = s.owner := by rw [plain];rfl
  rw [revise,e]

theorem revise_ordinary (l r : Option Refit) (ss : List SiteData) :
    ((ss.map (revise l r)).filter fun s => s.owner.isNone) =
      ss.filter fun s => s.owner.isNone := by
  induction ss with
  | nil => rfl
  | cons z zs ih =>
    cases h : z.owner with
    | none => simp [revise_plain l r z h,h,ih]
    | some o =>
      have full : (revise l r z).owner = some (reowner l r o) := by simp [revise,h]
      simp [full,h,ih]

structure Candidate (D : Directory) (root : ℕ) (I J : Inputs) (K G : Finset Point) (u u' : Name)
    (p : Point) (x y : Data) (done_ q : Heap) (l r : Option Refit) (win : Hull.Window)
    (stream : List Loc) : Prop where
  mask : Compressed y q (dressed l r done_)
  names : IndexedHull.Names (candidate x y l r stream) J G u'
  keep : ∀ z ∈ I.visible, z ≠ p → u' z = u z
  rim : IndexedHull.Updated x (candidate x y l r stream) win D I J K G p u u'
  tags : TaggedCuts (candidate x y l r stream)
  rootAt : win.root = root

include w
theorem Repaired.candidate (D : Directory) :
    ∃ q u' stream, Candidate D root I J K G u u' p x y done_ q ll rr win stream := by
  obtain ⟨q,mask⟩ := w.logical
  obtain ⟨u',stream,names,keep,rim⟩ := w.rim (nextData:=Codec.candidate x y ll rr []) rfl D
  obtain ⟨_,phase,_⟩ := w.prior
  have inside := phase.ready.inside
  have tags := inside.tags phase.ready.model
  exact ⟨q,u',stream,mask,names,keep,rim,tags,w.window.rootAt⟩

theorem Repaired.candidate_runs {stream : List Loc}
    (proposal : Candidate D root I J K G u u' p x y done_ q ll rr win stream)
    (graph : LiveGraph (Codec.candidate x y ll rr stream) root base outer tab)
    (logic : Logical (Codec.candidate x y ll rr stream) J G u')
    (bases : Bases D J (Codec.candidate x y ll rr stream) outer)
    (ov : SpineOverlay (Codec.candidate x y ll rr stream) outer (finalHeap win D I J G u' p q))
    (regs : Fin 32 → Word) :
    ∃ v core, deliver.Runs (t.extend regs) v (46*(delivered I J p).length+101)
          (t.size+(delivered I J p).length) ∧ v.reg (initial 9) = .ptr root ∧
      SpineBack.Output false D I J G p u' v.heap core f (v.reg (initial 0)) ∧
      Compressed (Codec.candidate x y ll rr stream) (finalHeap win D I J G u' p q) core :=
  w.deliver_runs proposal.mask (w.route proposal.mask graph logic bases ov rfl proposal.rim.2.2.2.1)
    regs

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
