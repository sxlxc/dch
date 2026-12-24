module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreFirstGuards
import Mathlib.Tactic

/-! Follow the actual next links from the stationary header and identify all station requests on the resulting tape. -/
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

/-- A single circuit from the permanent header. Each advancing step
reads the successor, tests the sentinel, reads the cell payload and
conses the returned slot. -/
inductive Tour (g : ReversePatch.Links.Store) : Ref → ReversePatch.Tape → ℕ → Prop
  | stop {q : Ref} : g.next q=none → Tour g q [] 2
  | advance {q : Ref} {r : Point} {x : Slot} {xs : ReversePatch.Tape} {t : ℕ} : g.next q=some r → g.payload (some r)=some x →
      Tour g (some r) xs t → Tour g q (x::xs) (t+4)

theorem walk (path : ReversePatch.Links.Path g q xs none) (data : ∀x∈xs,g.payload (ref x)=some x) :
    Tour g q xs (4*xs.length+2) := by
  induction xs generalizing q with
  | nil => exact .stop path.first_edge.1
  | cons x xs ih =>
    have next := (List.isChain_cons_cons.mp path).2
    rw [List.length_cons,show 4*(xs.length+1)+2=4*xs.length+2+4 by omega]
    exact .advance (r:=x.1) path.first_edge.1 (data _ List.mem_cons_self)
      (ih next fun _ m => data _ (.tail _ m))

theorem member (cv : Spine.Cover ss rev xs) (mem : z∈ends ss.certs ss.equalities) :
    Spine.address b.point z∈none::refs xs := by
  have sub : ss.slots++held rev⊆xs := fun _ m => cv.2.mem_iff.mpr m
  have incident := Spine.incident (ss:=ss) (Spine.marks ss rev) ((ss.index _).mp mem)
  rcases incident.1 with rfl|out
  · simp [Spine.address,Spine.atGuard]
  obtain ⟨x,m,start_,_⟩ := out.mono sub
  have eq := cv.1.ref_eq m
  rw [start_] at eq
  rw [Spine.address,eq]
  exact .tail _ (List.mem_map_of_mem m)

def keyOf (tip : Point) : Ref → Plan.Label
  | none => .binding tip
  | some p => .sample p

def orders (tip : Point) (xs : ReversePatch.Tape) := (none::refs xs).map (keyOf tip)
def addr (id : Plan.Map) (tip : Point) := id ∘ keyOf tip

theorem unique (ok : ReversePatch.Links.Valid g xs) (tip : Point) : (orders tip xs).Nodup := by
  apply List.Nodup.map
  · intro x y
    cases x <;> cases y <;> simp [keyOf]
  exact List.nodup_cons.mpr ⟨disjoint_header xs,ok.unique⟩

end Axis

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
