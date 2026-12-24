module
public import DCH.Unified.Merger.TwoPhaseEngine.EngineChain
public import DCH.Unified.Merger.TwoPhaseEngine.ReverseStart
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open PerturbCmp Overlay MergerBands CertRefine ColumnRay
open scoped Classical
open GuardWindowBridge Schedule DisjointCoreBack DisjointCoreTwoPhase.Engine
open Fusion TaggedLane MergerCharges

variable {r : ℕ} {I J : Inputs} {K G : Finset Point} {b flip : Bool}
  {p : Point} {xs : List Point} {f : Heap}

/-- Data at the boundary of the two passes. The validity conditions
concern the live stack, its physical candidate layouts and the retained
forward headers. The machine witnesses are produced by the two loops. -/
structure HandoffData (s : State) (scan : StageSource r I J K G b flip p xs f)
    (frame : Heap) (limit : ℕ) where
  τ : Params
  history : Slab τ scan
  tab : CandidateTable ((painted τ J G).side b).toFinset
  raw : List (Second.Bands τ scan)
  blocks : List (HeldSegment ((painted τ J G).side (!b)).toFinset (scan.x.family τ (!b)) tab)
  zs : List SiteData
  base : Heap
  rel : Second.Bands τ scan → SiteData → Prop
  stack : CoalescingStack (fun j band => Second.Pinned.Ready j base scan.data (!b) τ band)
    base rel s.heap (saved s (arg 3)) raw.reverse zs blocks.reverse
  recorded : Second.HistoryStack history raw
  tag : Tagged base (scan.data.lane b) (scan.data.jump b)
  room : s.size + (10+4*xs.length+3*blocks.length) ≤ limit
  fuel : ℕ
  windows : EdgeWindows ((painted τ J G).side b).toFinset
    (discretize ((painted τ J G).side (!b)).toFinset (scan.x.family τ (!b)))
  maintain : ∀ v ys rest, Second.Constructed scan.data b τ base zs blocks s (fun _ => .nil) v ys →
    Refine.Layout rest v (Second.jobs blocks ys) [] → (∃ z ∈ ys, z.inner ≠ []) →
    ∃ P, Refine.Maintains scan.data b τ rest limit P ∧ P v (Second.jobs blocks ys) [] fuel
  headers : ∀ a z, rel a z → Second.Plain τ a z
  divHeap : Heap
  cleanup : ∃ dead phy tape retired pool entries events,
    Debris s dead divHeap frame phy tape retired pool entries events I J K G ∧
    ∀ v ys, Second.Constructed scan.data b τ base zs blocks s (fun _ => .nil) v ys →
      Region base (dead ∪ (Emit.eventHeap events ∪ (divHeap ∪ frame)))
        (zs.reverse.flatMap payloadRows ++ ys.reverse.flatMap descriptors)

variable {s : State} {frame : Heap} {limit : ℕ} {scan : StageSource r I J K G b flip p xs f}

abbrev HandoffData.L (d : HandoffData s scan frame limit) := scan.x.family d.τ (!b)
abbrev HandoffData.slab (d : HandoffData s scan frame limit) := d.recorded.repaired

theorem HandoffData.initialize (d : HandoffData s scan frame limit) (outside : Heap)
    (region : ∀ v ys, Second.Constructed scan.data b d.τ d.base d.zs d.blocks s (fun _ => .nil) v ys →
      Region d.base outside (d.zs.reverse.flatMap payloadRows ++ ys.reverse.flatMap descriptors))
    (v ys) (built : Second.Constructed scan.data b d.τ d.base d.zs d.blocks s (fun _ => .nil) v ys) :
    ∃ rest, Region rest outside (d.zs.reverse.flatMap SiteData.ids) ∧
      ∃ P, Refine.Stable d.windows scan.data b d.τ rest limit P ∧ P v (Second.jobs d.blocks ys) [] d.fuel := by
  obtain ⟨rest,kept,layout⟩ := built.layout (region v ys built)
  have ok : ∃ P, Refine.Maintains scan.data b d.τ rest limit P ∧ P v (Second.jobs d.blocks ys) [] d.fuel := by
    by_cases busy : ∃ z ∈ ys, z.inner ≠ []
    · exact d.maintain v ys rest built layout busy
    push Not at busy
    obtain ⟨_,_,run⟩ := built.2.2
    have size : v.size ≤ s.size + capacity ys + C_col_space*(1+Second.width ys.reverse) := run.output_size
    have room := (d.slab.source_size d.recorded.packet d.stack built.1.models).2
    have := d.room
    exact built.vacant (d.slab.widths d.stack) layout (by omega) busy d.fuel
  obtain ⟨P,m,pre⟩ := ok
  exact ⟨rest,kept,m.stable pre (d.slab.positive (fun k h => (d.history.fr.rev k h).shrink
    d.history.fr.shrink Set.Subset.rfl) d.stack built.1.models) d.windows⟩

end DCH.Unified.Merger.TwoPhaseEngine
