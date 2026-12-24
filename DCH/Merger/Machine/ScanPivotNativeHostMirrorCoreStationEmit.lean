module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreTour
import Mathlib.Tactic

/-! Populate coordinates and cyclic successors for the addressed search tape. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
open PointerMachine FingerTree.Code Merger Merger.Physical SourceSplice SharedHandle SharedHandle.Creation
open BridgeCode PaperReplace PaperReplace.Direct ClippedLookup Overlay ApplyShortcuts SpliceView
open HeapFrame (Names)
open scoped Classical

variable {h k : Storage} {i : ℕ} {I : Inputs} {d : Bool} {φ : Names} {manager : Direct.Active I}
local notation "initial_" => List.toFinset (Inputs.side I d)
open BridgeCode.Capture SharedHandle.Alignment TwoSource

namespace Axis
open Historical GuardIndex ReversePatch ReversePatch.Links
variable {S V : Finset Point} {G K : Finset Shortcut}
  {table : CandidateTable S} {tab : CandidateTable V}
  {a b z : SiteEnd S V G} {ss : Sites table a b}
  {rev : Opposite (K:=K) tab ss.bands}
  {g : ReversePatch.Links.Store} {xs : ReversePatch.Tape} {q r : Ref}
  {id : Plan.Map} {tip : Point} {cost : ℕ}

def sampleRow (p : Point) (next : ℕ) : Plan.Row := fun f => match f.val with
  | 2 => .ptr next
  | 3 => .scalar p.1
  | 4 => .scalar p.2
  | 5 => .scalar 1
  | _ => .nil

def emit (id : Plan.Map) (tip : Point) : Ref → List Ref → Plan.Entries
  | q,[] => [(keyOf tip q,sampleRow (q.getD tip) (addr id tip none))]
  | q,x::xs => (keyOf tip q,sampleRow (q.getD tip) (addr id tip x))::emit id tip x xs

theorem emit_labels (id : Plan.Map) (tip : Point) (q : Ref) (ns : List Ref) :
    (emit id tip q ns).map Prod.fst=(q::ns).map (keyOf tip) := by
  induction ns generalizing q with
  | nil => rfl
  | cons x xs ih => rw [emit,List.map_cons,ih];rfl

structure Line (h : Storage) (id : Plan.Map) (tip : Point) (g : ReversePatch.Links.Store)
    (ns : List Ref) : Prop where
  samples : ∀q∈ns,Sample h (addr id tip q) (q.getD tip)
  next : ∀q∈ns,read h (addr id tip q) 2=some (.ptr (addr id tip (g.next q)))

theorem held {ns : List Ref}
    (ready : Plan.Loaded h id (emit id tip q ns))
    (chain : (q::(ns++[none])).IsChain (Edge g)) :
    Line h id tip g (q::ns) := by
  suffices all : ∀x∈q::ns,h.lookup (addr id tip x)=some
      (sampleRow (x.getD tip) (addr id tip (g.next x))) by
    constructor
    · intro x mx
      let p := x.getD tip
      refine ⟨⟨p.1,p.2,1⟩,by simp [RayScan.Homogeneous.At,p],?_⟩
      unfold FingerTree.Code.read
      rw [all _ mx]
      exact ⟨rfl,rfl,rfl⟩
    intro x mx
    unfold FingerTree.Code.read
    rw [all _ mx]
    rfl
  induction ns generalizing q with
  | nil =>
    intro x mx
    obtain rfl := List.mem_singleton.mp mx
    have next := (List.isChain_cons_cons.mp chain).1.1
    rw [next]
    exact ready _ List.mem_cons_self
  | cons x ns ih =>
    obtain ⟨e,tail⟩ := List.isChain_cons_cons.mp chain
    intro y my
    rcases List.mem_cons.mp my with rfl|later
    · rw [e.1]
      exact ready _ List.mem_cons_self
    exact ih (fun _ m => ready _ (.tail _ m)) tail _ later

end Axis

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
