module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenBoardContext
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenLogical
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SurfaceInput
import Mathlib.Tactic

/-! Recover the observer's witnesses without fixing an exterior archive in advance. -/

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

/-- Inputs supplied by the sweeps and the saved register banks. -/
structure OpenSurface (D : Directory) (k : ℕ) {M : ℕ} {r : Frame (A (3072+M))}
    (q : Routed r y events div initial final s a elapsed work) : Prop where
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
  cuts : CutUndo.Saved job (Repair.cuts (logWords q))
  words : Cost.Recorded (Repair.words (logWords q)) job.x job.lo job.a.pivot job.hi
  pins : Repair.Stored job (regs q ∘ Repair.serviceSlot)
  contacts : Ticket.Captured job (Repair.moreNotes (regs q ∘ Repair.serviceSlot))
  west : ∀ v : Fin (3072+M) → Word, (walked _ false).value (signals q v) = .ptr a.left.addr
  east : ∀ v : Fin (3072+M) → Word, (walked _ true).value (signals q v) = .ptr a.right.addr

variable {M α β : ℕ} {D : Directory} {k : ℕ} {r : Frame (A (3072+M))}
  (q : Routed r y events div initial final s a elapsed work)

theorem open_surface (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (dir : DirStored10 D f (I.points ∪ xs.toFinset))
    (pkt : Supplied D f (src.reg (Start.reg 1)) flip xs)
    (entry : (SavedPins.observe (current_chords α β) M).saved job (r.reg ∘ shelf _))
    (held : (indexed α β).holds job.x I K ∧ AtView D root I K u k h job.x p)
    (search : Bridge.Searches job events div) :
    OpenSurface D k q := by
  obtain ⟨⟨⟨guard,tags,old⟩,free,nil,clean,_⟩,graph⟩ := held
  have reg := (SavedPins.observed entry).1
  obtain ⟨cuts,words,_⟩ := read_guard q reg (fun _ => .nil)
  exact ⟨actual,edit,dir,pkt,search,graph,packet_bases actual edit graph pkt,old,tags,guard,
    free,nil,clean,cuts,words,saved_notes q entry,stored_contacts q entry,fun v => (read_guard q reg v).2.2.1,
    fun v => (read_guard q reg v).2.2.2⟩

variable {q}

theorem OpenSurface.booked (z : OpenSurface D k q) {ctx : Context q}
    (valid : Context.Valid q ctx) : Booked D k q ctx :=
  ⟨z.built,z.edit,z.search,z.graph,z.packet,z.old,z.tags,z.guards,z.free,z.nil,z.clean,valid⟩

open EnclosedSpan.SweepEdges SideRun
open PhysMergerStep Historical Exchange ArchiveWindow

theorem OpenSurface.launch (z : OpenSurface D k q) {left right : Bool}
    (firm : ∀ w ∈ History.plain job.x b, Normal.Firm w.handle w.storage)
    (active : left || right) (flags : ∀ᶠ t in levels, ∀ v : First a (Finish.middle r) elapsed t,
      Passage v s y events div initial final work →
      Boundary.west v.pass.ctx.w = left ∧ Boundary.east v.pass.ctx.w = right)
    (spare : Fin Board.DeviceWidth → Word) (otherReg : Fin 124 → Word)
    (packet_ : spare ∘ Board.packet = q.packet) :
    ∃ t, ∃ v : First a (Finish.middle r) elapsed t, ∃ scope bank l r n,
      Board.Executed q left right spare otherReg scope bank n ∧
      Board.Served q v left right scope bank l r n ∧ Board.Uniform q left right scope l r n :=
  Board.uniform q z.edit (arc_preconditions z.built z.edit z.edit.pivot.2.2.2 z.clean firm z.guards)
    z.search active flags spare otherReg packet_

end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
