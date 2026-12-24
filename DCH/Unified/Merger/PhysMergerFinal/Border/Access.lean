module
public import DCH.Unified.Merger.PhysMergerFinal.Border.Support
public import DCH.Unified.Merger.TwoPhaseEngine.FrontScan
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

open ArchiveWindow Second CutList

theorem access (ok : Support job.data job.ext h) (legal : J.Legal)
    :
    ∀ᶠ τ in levels,
      TwoPhaseEngine.Cursor.Model job.data (!side) τ (oldInner job τ) (job.x.family τ (!side)) ∧
      ∃ loc, Ribbon.Locator job.data (!side) τ loc ∧
        Ribbon.Scanner job.data side τ h (edited job τ) (oldInner job τ) (job.x.family τ (!side)) loc := by
  filter_upwards [front_access job.post legal,ok.lane side,ok.lane (!side),
    job.post.model.exact,Contact.guards (ok.pins job.post.pins) (!side),
    Wing.clipped_signs h job.data (!side),
    Contact.signs (job.data.lane side) (job.data.lane (!side)),
    Stage2Input.ofPostFront job.post legal] with τ lane left right now gds sg signs pre
  obtain ⟨e,_⟩ := pre
  have first := left (lane _)
  have other := right (lane _)
  obtain ⟨loc,inv,both⟩ := Contact.direct_road other job.lo
  have mem (z : Point) (m : z ∈ ClippedChain (oldInner job τ) ∅) : loc z ∈ job.data.lane (!side) :=
    (both true).mem z ((Contact.raw_chain _) ▸ m)
  have steps (east) : Wing.RawPath east (oldInner job τ) τ h loc := by
    refine ⟨fun _ m => (both east).eval _ ((Contact.raw_chain _) ▸ m),
      fun _ m => other.pin.caches _ (mem _ m),?_⟩
    intro a b edge
    rw [Wing.Arc,Contact.raw_chain] at edge
    exact (both east).step _ _ edge
  have cuts : ∀ k ∈ (job.x.family τ (!side)), k.Local (upperClosure (edited job τ)) (upperClosure (oldInner job τ)) :=
    fun k m => (e.fr.rev k m).shrink e.fr.shrink Set.Subset.rfl
  have gp := e.fr.gp
  rw [Finset.union_comm] at gp
  have valid : ∀ k ∈ job.data.cuts (!side), (k.left.eval τ).1 < (k.right.eval τ).1 := by
    intro k mk
    obtain ⟨_,_,br,_,_⟩ := gds k mk
    obtain ⟨w,mw,own⟩ := br.nonempty
    obtain ⟨_,ev,_⟩ := ((now (!side)).2.2 w mw k mk).mp own
    unfold SymbolicCreate.SymShortcut.evalOption at ev
    split at ev
    · assumption
    · contradiction
  exact ⟨⟨other.chain,(now (!side)).2.2,(now (!side)).1.apart,(now (!side)).1.region⟩,
    loc,⟨inv⟩,⟨⟨first,other,steps,mem,cuts,signs,gp,e.fr.dis.symm⟩,
    fun d => ok.lanes d (job.post.lanes d),cuts,
    ⟨other,(now (!side)).2.2,(now (!side)).1.region,valid,gds,ok.pins job.post.pins,(now (!side)).1.apart⟩,sg⟩⟩

end DCH.Unified.Merger.PhysMergerFinal.Border
