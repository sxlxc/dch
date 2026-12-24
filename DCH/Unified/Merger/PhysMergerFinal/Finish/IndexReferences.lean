module
public import DCH.Unified.Merger.DisjointCore.Unspaced
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexCombined
import Mathlib.Tactic

/-! Physical reference obligations for owner records and endpoint edges, separated from logical archive geometry. -/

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

open CrossingWire (Item WireStore wireArgs wireCrossingsRoutine)
variable {wire : WireStore} {post boxes : Heap} {ps : List Item} {jobs : List Job}

open Retiring
variable {low_ : Choice job false} {high_ : Choice job true} {g : Heap}
  {u' : Store (16+16) 10}

open TieBookWrapper (Row)
variable {i : ℕ} {v : Loc} {d : Bool} {tab : IncidentTable}
  {x : Data} {cs : List Cut} {r : Row} {k : Heap} {idx : IncidentRec}

open GuardWindow
open LocalSearch (Clipped Fence)
open CrossingWire (restrictRows restrictRows_lookup QueueRows)
open SymbolicBridgeSearch (SymSepRow TaggedPointRow)
variable {finalHeap phy : Heap} {e : Event} {ys : List Event}

open ArchivePath (Walk)
open BackPrep (FreshSites siteLinkHeap)
open CrossingWire (sideSites)
variable {first : First a target elapsed τ} {sta change : List SiteData}
  {l r' : DisjointCoreBack.Segment}
  {west : low_.Input} {east : high_.Input} {lane : Fin 16 → Word}

open BackChain (Preparation)
open RenewPrep (laneTail)
variable {w : FreshSites l} {e' : FreshSites r'}

variable {plan : Plan} {win : Hull.Window} {qs : List GuardWindow.Queue.Ticket} {rs : List SearchResult}

variable {beforeHeap : Heap} {ls rt : Tip.Register} {c : Cut} {z : Choice job d}
  {pair : Pair low_.blank high_.blank ⟨lane,wire.heap⟩}


open Indexing
open HitBalance (edge)
variable {σ : Loc → Loc} {keep : Bool → List SiteData}

namespace Indexing
variable {left right : Word}

variable {ids : List ℕ} {row : Row} {z y' : SiteData} {j : Job} {it : Item}
  {ss : List SiteData} {word : Word}

open DisjointCoreCreate
variable {tags : Relabel.Links}

open TaggedLane
variable {v' : Loc}

open ArchivePath (laneIds)

structure Pointers (x : Data) (z : SiteData) : Prop where
  edge : ∀ hi, ∀ l ∈ (z.endAt hi).line,
    l.a ∈ x.all ∧ l.b ∈ x.all ∧ x.hitSource l ∧ ∀ v ∈ l.hitB, x.hitPoint v
  owner : ∀ o ∈ z.owner, o.left ∈ x.all ∧ o.right ∈ x.all ∧
    o.leftSrc ∈ x.all ∧ o.rightSrc ∈ x.all

theorem Pointers.names (refs : Pointers x z) (mz : z ∈ x.archive d)
    (c : BareCertificate τ J x) (pair : History.Paired τ J x (!d))
    (present : ∀ s ∈ x.archive d, s.owner = none → s ∈ History.plain x d)
    (span : z.owner = none → Log.Slice x d z) : Names x d z := by
  refine ⟨?_,refs.edge,?_,?_,span⟩
  · intro hi
    cases own : z.owner with
    | none =>
      obtain ⟨l,r,e,lo,up⟩ := span own
      apply in_all (d:=d)
      rw [e]
      cases hi
      · rw [List.append_assoc]
        exact List.mem_append_right _ (List.mem_of_head? lo)
      exact List.mem_append_left _ (List.mem_of_getLast? up)
    | some o =>
      obtain ⟨_,_,lo,up,_⟩ := (c.directions d).crossings z mz o own
      obtain ⟨_,_,a,b⟩ := refs.owner o own
      cases hi
      · exact lo.symm ▸ a
      exact up.symm ▸ b
  · intro hi est
    obtain ⟨P⟩ := pair
    have pick := FourHits.selected c P (by simpa using present) z (by simpa using mz) hi est
    obtain ⟨_,_,_,_,l,ml,_,_,q,mq,_⟩ := pick
    exact ⟨_,ml,fun _ => Option.isSome_iff_exists.mpr ⟨_,mq⟩⟩
  intro own
  obtain ⟨o,mem⟩ := Option.ne_none_iff_exists'.mp own
  exact ((c.directions d).crossings z mz o mem).1

theorem archive_simple (body : x.bodyIds.Nodup) (d : Bool) : (x.archive d).Nodup := by
  change (_ ++ x.both.flatMap SiteData.ids).Nodup at body
  have sep := (List.nodup_flatMap.mp (List.nodup_append.mp body).2.1).2
  have nd : x.both.Nodup := by
    apply List.Pairwise.imp _ sep
    rintro z y h rfl
    exact h (a:=z.addr) (by simp [SiteData.ids]) (by simp [SiteData.ids])
  cases d
  · exact (List.nodup_append.mp nd).1
  exact (List.nodup_append.mp nd).2.1

theorem logical_covered (logic : Logical x J G u) (d : Bool) :
    Covered x d (x.archive (!d)) := by
  intro z mz u mu hit
  obtain ⟨kind,l,ml,v,mv,w,mw,_⟩ := hit
  have oriented := logic.oriented _ _ mz u mu kind l ml v mv w mw
  rw [Bool.not_not] at oriented
  rcases oriented with e|⟨c,mc,lft,rgt⟩
  · obtain ⟨_,pre,tail,seq⟩ := e
    have m : v ∈ x.lane d := by simp [seq]
    exact ⟨.inl v,by simpa [HitBalance.slots] using m,kind,l,ml,v,mv,w,mw,rfl,pre,tail,seq⟩
  exact ⟨.inr c,by simpa [HitBalance.slots] using mc,kind,l,ml,v,mv,w,mw,lft.symm,rgt.symm⟩

theorem Forecast.of_logical {bg : Basis job} (pr : Projection job left right x (Relabel.loc tags))
    (body : x.bodyIds.Nodup)
    (arc : ∀ d, x.archive d =
      prefixRows plan ids ps sta change b tags d ++ refresh tags (bg.stock d))
    (reverse : ∀ d, ∀ c ∈ Retiring.surviving job d, ∃ k ∈ x.cuts d, c.addr = k.addr)
    (logic : Logical x J G u)
    (present : ∀ d, ∀ z ∈ x.archive d, z.owner = none → z ∈ History.plain x d)
    (refs : ∀ z ∈ x.both, Pointers x z) :
    Forecast job left right plan ps sta change ids x tags bg := by
  obtain ⟨τ,⟨pad,c,_⟩,pf,pt⟩ :=
    (logic.geometry.and ((History.from_logical logic false).and
      (History.from_logical logic true))).exists
  have pair : ∀ d, History.Paired τ (painted τ J G) x d := by
    intro d; cases d; exact pf; exact pt
  have mem {d : Bool} {z : SiteData} (mz : z ∈ x.archive d) : z ∈ x.both := by
    cases d
    · exact List.mem_append_left _ mz
    exact List.mem_append_right _ mz
  refine ⟨pr,body,arc,?_,?_,FourHits.capacity c.bare pad logic.index (archive_simple body)
    present pair,reverse⟩
  · intro d z mz
    have n : z ∈ x.archive d := by rw [arc];exact List.mem_append_left _ mz
    exact (refs _ (mem n)).names n c.bare (pair _) (present _) (logic.index.span d z n)
  intro d
  exact targets_of_certificate c.bare (pair _) (present _) (List.Subset.refl _)
    (fun _ m hi _ l ml => ((refs _ (mem m)).edge hi l ml).2.2.1) (logical_covered logic d)

end Indexing
end DCH.Unified.Merger.PhysMergerFinal.Finish
