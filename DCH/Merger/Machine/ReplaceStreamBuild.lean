module

public import DCH.Merger.Machine.ReplaceStreamFrame

/-! Construct the guard list needed by the native window builder
from the two phase outputs. No cut register, list head, site row
or directory stamp of the new interval is an input. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open scoped Classical

variable {was : Storage} {t v : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {root l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
  {post : SplicePost was t I d p L root l r A B es xs slots} {prior room : Point→Bool→ℕ}
local notation "J" => I.replace d p L

variable {s : Mem} {dir : ℕ} {addr : Tagged→ℕ} {old : Ray→Option RayRow}
  {lost born : List Row} {ent : BridgeEntry post prior v room} {atlas : Atlas I (fun g => SharedHandle.Creation.cells g A B)}
local notation "before_" => BridgeImage was I root l r A B es prior dir addr old atlas

local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)
variable {G : Finset Shortcut} {table : CandidateTable (I.side (!d)).toFinset} {a b c e : SiteEnd (I.side (!d)).toFinset (I.side d).toFinset G}
  {whole : Sites table a b} {part : whole.Local c e} {first last : SiteEnd (I.side (!d)).toFinset ((I.replace d p L).side d).toFinset G}
  {after_ : Sites table first last} {n : ℕ} {patch : ArchivePatch part after_ n}

variable {plan : WindowPlan (I:=I) (d:=d) (p:=p) (L:=L) patch} {oldRows : List SiteRow} {u : Mem}
local notation "ds" => drafts plan.nextFaces patch.window.live
local notation "targets_" => targets plan.owner ds
local notation "start_" => prime s (plan.owner (ownerKey patch.low)) (plan.owner (ownerKey patch.high))

variable {arr : ColumnArray (UpperChain (discretize ((I.replace d p L).side d).toFinset G))} {work : ℕ}

structure WindowPlan.Loaded (plan : WindowPlan (I:=I) (d:=d) (p:=p) (L:=L) patch) (s : Mem)
    (oldRows : List SiteRow) : Prop where
  prior : MarkedSites s.heap plan.faces plan.pub plan.owner whole plan.start oldRows plan.P plan.D plan.loc plan.inc d
  data : ∀z∈drafts plan.nextFaces patch.window.live,plan.DraftData s.heap z
  reserved : ∀i∈plan.P,i∈s.heap.keys
  vacant : ∀z∈patch.window.live.records,let j:=plan.owner (ownerKey z)
    read s.heap j 0=some .nil ∧ j≠plan.start ∧ j∉plan.P

theorem WindowPlan.Loaded.owners (load : plan.Loaded s oldRows) {i} (m : i∈targets_) :
    read s.heap i 0=some .nil ∧ i≠plan.start ∧ i∉plan.P := by
  rw [target_names] at m
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
  exact load.vacant z mz

theorem WindowPlan.Loaded.run (load : plan.Loaded s oldRows)
    (rows : ent.Boundaries s dir addr plan.pub) (lay : QueueLayout plan post room dir addr oldRows)
    (stream : PhaseStream patch arr work) :
    let input := portStream plan.owner plan.pub plan.nextFaces stream.margins stream.raw
    ∃u time,input.Runs s u time ∧ time≤12*n+32*patch.window.live.records.length+52 ∧
      u.size=s.size ∧ plan.Queued u oldRows ∧ ent.Boundaries u dir addr plan.pub ∧
      FeedFrame start_ u targets_ := by
  have idle : Idle s.heap targets_ := fun _ m => (load.owners m).1
  obtain ⟨u,time,run,paid,pending,cur,low,high,f⟩ :=
    run_stream plan.owner plan.pub plan.nextFaces stream s plan.target_unique idle
  have h := lay.frame rows f
  obtain ⟨_,_,_,_,_,_,_,_,zero,nil_,_⟩ := post.ports
  have size : u.size=s.size := congrArg Finset.card f.1
  have stored := f.archive idle load.prior (fun hit => (load.owners hit).2.1 rfl)
    (fun v mv hit => (lay.guards hit).2 (List.mem_map_of_mem (f:=SiteRow.addr) mv))
    (fun q hit => (load.owners hit).2.2 (plan.private_ q))
  refine ⟨u,time,run,paid,size,⟨stored,pending,?_,?_,low,high,cur,
    (h.frame.ports _ (by decide)).trans nil_,(h.frame.ports _ (by decide)).trans zero⟩,h,f⟩
  · intro z m
    obtain ⟨ready,held⟩ := load.data z m
    refine ⟨f.draft idle ready,?_⟩
    intro a b eq
    obtain ⟨one,two,data⟩ := held a b eq
    refine ⟨one,two,?_⟩
    intro i mi pair mp
    exact ⟨f.route idle (data i mi pair mp).1,f.route idle (data i mi pair mp).2⟩
  · intro i mi
    rw [f.1]
    exact load.reserved _ mi

end DCH.Merger.Physical.PaperReplace
