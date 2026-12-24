module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SurfaceInput
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OwnerPatchService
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
open DisjointCoreCreate.Relabel (Links)
variable {M γ : ℕ} {D : Directory} {k : ℕ} {r : Frame (A (3072+M))}
  {q : Routed r y events div initial final s a elapsed work}
  {c : Records q} {z : Lookup (3072+M)}

/-- Output facts for a splice of the archive and incident index. -/
structure Settlement (a' : Body q c) (D : Directory) (z : Lookup (3072+M)) (γ : ℕ) where
  x : Data
  w : SpineBack.Window
  tags : Links
  base : Heap
  placed : Heap
  tab : IncidentTable
  proof : Evidence a' D x w base placed tab (Repair.triple flip)
  predict : Predict q c a'.ids x tags
  geometry : Body.Geometry job x tags
  clean : DisjointCoreCreate.Boundaries x
  start : Selective.Starts x w J G
  local_ : Selective.Local x w J G
  jump : x.jump = installed c.plan.jumps c.plan.jobs
  left : w.left = job.l
  right : w.right = job.right
  west : (w.cuts false).mid.map Loc.addr = c.plan.left.vs.map Loc.addr
  east : (w.cuts true).mid.map Loc.addr = c.plan.right.vs.map Loc.addr
  values : Fin (3072+M) → Word
  cost : ℕ
  run : z.call.Runs (z.start q) ⟨values,q.output.heap⟩ cost y.size
  provided : Provided q values c z.inputs w
  price : Records.Charges q c a'.join x w 99000 γ cost

def Application (γ : ℕ) (look : Bool → Bool → Lookup (3072+M)) : Prop :=
  ∀ {root I J K G u b flip p xs h f src out mid D k}
    {job : Work root I J K G u b flip p xs h f src out}
    {a : Enclosed job mid} {events div y initial final s elapsed work}
    {r : Frame (A (3072+M))}
    (q : Routed r y events div initial final s a elapsed work)
    (c : Records q), Surface D k q c →
    Predictable q c ∧ ∀ a' : Body q c, ∃ stage : Settlement a' D (look flip b) γ,
      ∀ᶠ t in levels, SpacingAt t (painted t J G) stage.x

theorem Settlement.published {a' : Body q c} {C : ℕ}
    (stage : Settlement a' D z γ)
    (density : ∀ᶠ t in levels, SpacingAt t (painted t J G) stage.x)
    (src : Surface D k q c) (firm : FirmTrees job.x) (bound : z.fixed b ≤ C) :
    ∃ packet_ : Published (indexed 99000 γ) D ((indexed 99000 γ).pricing.balance I K job.x)
      C (elapsed+1+(work+1+(q.time+1))) q z, packet_.pub.setup.code = Repair.triple flip := by
  have units_ : 1 ≤ units I J xs := by unfold units;omega
  have fits := bound.trans ((Nat.mul_one C).symm.le.trans (Nat.mul_le_mul_left C units_))
  exact stage.proof.publish src.built src.edit src.free src.nil (src.old b) src.search src.graph
    src.packet stage.predict stage.geometry density stage.clean firm stage.start stage.local_
    (Outlook.perm_plain stage.x) stage.jump stage.left stage.right stage.west stage.east
    stage.run stage.provided (by decide) stage.price (by omega)

def allowance (look : Bool → Bool → Lookup (3072+M)) :=
  let cost (flip : Bool) := (look flip false).fixed false + (look flip true).fixed true
  cost false + cost true

theorem fixed_le (look : Bool → Bool → Lookup (3072+M)) (flip b : Bool) :
    (look flip b).fixed b ≤ ceiling (allowance look) := by
  have le : allowance look ≤ ceiling (allowance look) := by
    unfold ceiling secondSpace
    omega
  apply le_trans _ le
  simp only [allowance]
  cases flip <;> cases b <;> omega

def Application.program {look : Bool → Bool → Lookup (3072+M)} (app : Application γ look) :
    PublishProgram (indexed 99000 γ) where
  action flip _ := Repair.triple flip
  chords := current_chords 99000 γ
  reserve := extraSpace (3072+M)
  observer := SavedPins.observe (current_chords 99000 γ) M
  record := ((captureSpace (3072+M)).trans (Banks.right 3 _)).trans
    ((Banks.right scratchWidth _).trans (Banks.right 16 _))
  recorded := fun entry => (SavedPins.observed entry).1.1.2
  C := allowance look
  code flip b := (look flip b).program b
  runs := by
    intro D root I K u k h J G side p xs flip f src out mid job a r n events div v y initial final work
      q edit dir pkt memo entry actual held search cap
    obtain ⟨c,input⟩ := surface q actual edit dir pkt entry held search
    obtain ⟨predicted,make⟩ := app q c input
    obtain ⟨a'⟩ := Surface.body q input predicted
    obtain ⟨finish,density⟩ := make a'
    obtain ⟨packet_,eq⟩ := finish.published density input held.1.2.2.2.2 (fixed_le look flip side)
    obtain ⟨t,m,go,wire⟩ := packet_.supply q (look flip side) actual edit memo search
    rw [eq,show n+1+(work+1+(q.time+1))+m = n+1+(work+1+(q.time+1+m)) by omega] at wire
    exact ⟨_,_,go.mono le_rfl cap,wire⟩

end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
