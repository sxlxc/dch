module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ArchiveDossier
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PacketBases
public import DCH.Unified.Merger.PhysMergerFinal.Finish.TempPatch
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ServiceNotes
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PublicationDirect
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory} {mid : Start.CursorMem}
  {job : Start.Work root I J K G u b flip p xs h f src out}
open Start
open Start.Refinement (First RunMem Slots arena active)
open TwoPhaseEngine
open DisjointCoreTwoPhase (R_tp port saved)
open GuardWindowBridge.Schedule (Event)
variable {a : Start.Enclosed job mid} {target : RunMem} {elapsed : ℕ} {τ : Params}
  {N : ℕ} {events : List Event} {div : Heap}

open DisjointCoreTwoPhase
open GuardWindowBridge Schedule
open CertRefine.Seed (Contains)
variable {s y : DisjointCoreTwoPhase.State} {work : ℕ} {initial final : Refine.Scratch}
  {archive : Heap}

variable {first : First a target elapsed τ}

set_option maxRecDepth 16384
namespace Block
open Traversal

theorem current_chords (α β : ℕ) {x : Data} {I : Inputs} {K : Finset Point}
    (held : (indexed α β).holds x I K) : historical.holds x I K := held.1

/-- Inputs supplied by the sweeps and the saved register banks. -/
structure Surface (D : Directory) (k : ℕ) {M : ℕ} {r : Frame (A (3072+M))}
    (q : Routed r y events div initial final s a elapsed work) (c : Records q) : Prop where
  built : Built job
  edit : PerturbedEdit I K b p xs J G flip
  dir : DirStored10 D f (I.points ∪ xs.toFinset)
  pkt : Supplied D f (src.reg (Start.reg 1)) flip xs
  search : Bridge.Searches job events div
  graph : AtView D root I K u k h job.x p
  packet : ∀ v ∈ job.vs, ∀ i ∈ v.base, i = D.base v.point.pt
  old : ∀ d, SpineFront.HistoricalTips job.x I K d
  tags : TaggedCuts job.x
  guards : Guarded job.x I K
  free : job.x.Unanchored
  nil : ∀ d i dir, job.x.jump d i dir = none
  clean : DisjointCoreCreate.Boundaries job.x
  left : c.left = q.selected.low.blank
  right : c.right = q.selected.high.blank
  cuts : CutUndo.Saved job (Repair.cuts (logWords q))
  words : Cost.Recorded (Repair.words (logWords q)) job.x job.lo job.a.pivot job.hi
  pins : Repair.Stored job (regs q ∘ Repair.serviceSlot)
  contacts : Ticket.Captured job (Repair.moreNotes (regs q ∘ Repair.serviceSlot))
  west : ∀ v : Fin (3072+M) → Word, (walked _ false).value (signals q v) = .ptr a.left.addr
  east : ∀ v : Fin (3072+M) → Word, (walked _ true).value (signals q v) = .ptr a.right.addr

variable {M α β : ℕ} {D : Directory} {k : ℕ} {r : Frame (A (3072+M))}
  (q : Routed r y events div initial final s a elapsed work)

theorem surface (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (dir : DirStored10 D f (I.points ∪ xs.toFinset))
    (pkt : Supplied D f (src.reg (Start.reg 1)) flip xs)
    (entry : (SavedPins.observe (current_chords α β) M).saved job (r.reg ∘ shelf _))
    (held : (indexed α β).holds job.x I K ∧ AtView D root I K u k h job.x p)
    (search : Bridge.Searches job events div) :
    ∃ c : Records q, Surface D k q c := by
  obtain ⟨c,l,t⟩ := blank_records q actual edit search
  obtain ⟨⟨⟨guard,tags,old⟩,free,nil,clean,_⟩,graph⟩ := held
  have reg := (SavedPins.observed entry).1
  obtain ⟨cuts,words,_⟩ := read_guard q reg (fun _ => .nil)
  exact ⟨c,actual,edit,dir,pkt,search,graph,packet_bases actual edit graph pkt,old,tags,guard,
    free,nil,clean,l,t,cuts,words,saved_notes q entry,stored_contacts q entry,fun v => (read_guard q reg v).2.2.1,
    fun v => (read_guard q reg v).2.2.2⟩

theorem Surface.body {c : Records q} (s : Surface D k q c)
    (predicted : Predictable q c) : Nonempty (Body q c) :=
  Block.body q s.built s.edit s.search (s.old b) s.cuts c s.left s.right
    (c.patchable s.built s.edit s.nil s.search s.words) predicted

theorem Surface.fresh {c : Records q} (s : Surface D k q c) (d : Bool) :
    Refine.References job.data d (Assemble.fresh q d) := by
  have both := SweepNames.initial_names q.pass s.edit s.clean
  by_cases e : d = b
  · subst d
    rw [Assemble.fresh,plainSide,ite_eq_left rfl]
    exact both.2
  have eq : d = !b := by cases d <;> cases b <;> first | rfl | contradiction
  rw [Assemble.fresh,plainSide,ite_eq_right e]
  rw [eq]
  exact both.1

end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
