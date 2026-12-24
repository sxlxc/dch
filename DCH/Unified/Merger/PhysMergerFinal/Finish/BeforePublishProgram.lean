module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Routed
public import DCH.Unified.Merger.PhysMergerFinal.Finish.LaunchTicket
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PublishProgram
public import DCH.Unified.Merger.PhysMergerFinal.Finish.BeforeReverseProgram
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Before
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 16384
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

open Block (area Routed)

structure PublishProgramWith (P : Invariant) where
  action : Bool → Bool → Repair.Suite
  chords : ∀ {x I K}, P.holds x I K → historical.holds x I K
  reserve : ℕ
  observer : Observer P (carry reserve)
  record : Fin 32 ↪ Fin (area (3+reserve))
  recorded : ∀ {root I J K G u side flip p xs h f src out}
    {job : Start.Work root I J K G u side flip p xs h f src out}
    {r : Block.Frame (3+reserve)}, observer.saved job (r.reg ∘ shelf _) →
    Cost.Recorded (r.reg ∘ (record.trans (spareMap _))) job.x job.lo job.a.pivot job.hi
  C : ℕ
  code : Bool → Bool → Routine (Block.count (3+reserve)) 10
  runs : ∀ {D root I K u k h J G side p xs flip f} {src out : Start.Memory} {mid : Start.CursorMem}
    (job : Start.Work root I J K G u side flip p xs h f src out)
    (a : Start.Enclosed job mid) (r : Block.Frame (3+reserve)) {n events div v y initial final work}
    (q : Routed r y events div initial final v a n work),
    PerturbedEdit I K side p xs J G flip →
    DirStored10 D f (I.points ∪ xs.toFinset) →
    Supplied D f (src.reg (Start.reg 1)) flip xs →
    Remembered h (u p) root (savedHull r) →
    observer.saved job (r.reg ∘ shelf _) → Start.Built job →
    (P.holds job.x I K ∧ AtView D root I K u k h job.x p) →
    Bridge.Searches job events div →
    y.size ≤ ceiling 0 * (volume I + xs.length) + f.keys.card →
    ∃ t m, (code flip side).Runs q.output t m (ceiling C * (volume I + xs.length) + f.keys.card) ∧
      WireInput P D (P.pricing.balance I K job.x) (ceiling C) (n+1+(work+1+(q.time+1+m))) job (bank t) (action flip side)

abbrev PublishProgram (α β : ℕ) := PublishProgramWith (Traversal.indexed α β)

theorem baseLimit {a : ℕ} (C n f : ℕ) (ge : a ≤ C) : ceiling a * n + f ≤ ceiling C * n + f := by
  unfold ceiling secondSpace
  gcongr

def PublishProgram.reverse {α β : ℕ} (c : PublishProgram α β) : ReverseProgram α β where
  action := c.action
  inputs job held := historical_inputs job (c.chords held).1 (c.chords held).2.1
  reserve := depth (area (3+c.reserve))
  save := carry _
  observer := c.observer
  C := ceiling c.C
  fits := peak_ceiling _
  code flip b :=
    let j := Finish.arg (Reserve (area (3+c.reserve))) 19
    .seq j (TicketFeed.restore c.record (second b))
      (.seq j (Block.after (3+c.reserve) b) (c.code flip b))
  runs := by
    intro D root I K u k h J G side p xs flip f src mid legal _ _ _ dir packet _
      out job a r elapsed memo seen built held all size
    have old := (c.chords held.1).2.2 side
    have recd := c.recorded (r:=r) (job:=job) seen
    obtain ⟨events,div,v,y,e,n,go,search,passages⟩ :=
      execute built legal all (TicketFeed.startup c.record r) (by rw [TicketFeed.notes];exact recd) 0 size
    have cap : y.size ≤ ceiling 0*(volume I+xs.length)+f.keys.card := go.output_size
    obtain ⟨q,after_⟩ := Block.after_runs built legal old search passages
    obtain ⟨t,m,run,wire⟩ := c.runs job a r q legal dir packet memo seen built held search cap
    let j := Finish.arg (Reserve (area (3+c.reserve))) 19
    have whole := Routine.seq_runs j (TicketFeed.restore_runs c.record recd.nodes.zero go) (Routine.seq_runs j after_ run)
    have bound := baseLimit c.C (volume I+xs.length) f.keys.card (Nat.zero_le _)
    exact ⟨t,_,whole.mono le_rfl (max_le bound (max_le (cap.trans bound) le_rfl)),wire⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Before
