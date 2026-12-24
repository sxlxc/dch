module

public import DCH.JoinDelete.ExtractorRouteRestoreFlags
import Mathlib.Tactic

/-! The actual two-merger deletion and publication keep both bits and all base addresses, including the retired pivot's base. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ExtractorGate
open PointerMachine FingerTree.Code Merger Merger.Physical SourceSplice ForkPath
open SharedHandle.Alignment (Item locate addresses)
open ExtractorMove (Mem)
open scoped Classical

variable {σ : Type} {op : Operations σ} {rep : σ → Inputs → LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {I J : Inputs} {loc : LocatorTable} {p : Point} {d : Bool} {L : List Point}

namespace Routed
open ForkPath.Borrowed.Compact
open Merger.Physical.PaperReplace.Direct.Junction.Gaps
open Books (ResidentState)
open History
open Zig

local notation "cap_" => bound Books.rate
variable {s : Cache} {g : Point → ℕ} {π : Equiv.Perm ℕ}
  {a : CallResult ResidentState}

open ExtractorMove (Local)
variable {D : Physical.Directory} {h : Storage} {dir l r i : ℕ}
  {u t : Local} {w z : History.State} {b : Port.Store}
  {book : LocatorTable} {e : Request} {fields : Port.Table a.state}

variable {k : Storage} {x : Cell} {xs A B : List Cell} {es : List Item}
open ExtractorInstall (cacheRows ready_copy)
open ForkPath.Borrowed

namespace Site
variable {x y : Site}


open Paper.Refresh

open Merger.Physical.BridgeCode (Script assign)
variable {j l₀ : ℕ} {pre post : List Cell} {pivot : Cell}
  {live : Point → Bool} {time units_ : ℕ}
local notation "leaf_" => pre++pivot::post
local notation "without_" => pre++post

variable {R U : Finset Point} {sd : Bool}
local notation "oldSet_" => (leafPoints (leaf_))
local notation "newSet_" => (leafPoints (without_))
local notation "erase_" => (eraseAt sd pivot.point)
local notation "down_" => Descent D h x y u l₀ pre pivot post R U sd d

variable {w v : Local} {ans out : CallResult Cache} {x' y' : Site}
local notation "first_" => (x.movedTo w.heap)
local notation "other_" => (y.movedTo w.heap)

local notation "removed_" => Removed D h x y u l₀ pre pivot post R U sd d i j w t v x' y' ans out

open LocatorStack (Stack BatchFrame After)
variable {slots : Point → List ℕ} {F : Finset Point}
local notation "client_" => (restricted h w.heap)
local notation "mid_" => newlyVisible (oldSet_∪R) (newSet_∪R)
local notation "news_" => newlyVisible (oldSet_∪R∪U) (newSet_∪R∪U)

variable {dst : Entry}
local notation "start_" => (v.extend (held j (t.reg 0)))
local notation "restored_" => Restored D client_ (x'.movedTo v.heap) y' slots
  mid_ news_ (t.reg 0) (v.reg 0) A B F l r start_ dst
local notation "passed_" => Passed first_ other_ (x'.movedTo v.heap) y' A B

variable {src : Entry}
local notation "exit_" => Exited D h x y F slots l r l₀ pre pivot post R U sd d
  src u i j w t v x' y' ans out A B dst

/-- The client owns the base records even after retiring one occurrence. -/
def Homes (D : Physical.Directory) (h : Storage) (F : Finset Point) :=
  ∀q∈F,D.base q∈h.keys

theorem Exited.kept_bits (act : exit_) (pin : Pinned h x y slots l r pivot.point i j)
    (homes : Homes D h F) :
    Homes D client_ F ∧
    ∀p∈F,∀f : Fin 9,f=3 ∨ f=4 →
      FingerTree.Code.read dst.heap (D.base p) f=FingerTree.Code.read x.heap (D.base p) f := by
  have run := act.removed
  have domain := act.before.cover
  have ready := run.reindex act.before.index act.before.clear
  have g := run.descent.after (fun _ => true) w.heap
  have reports := act.posted.before
  have frame := act.passed
  have upper (q) (hq : q∈newSet_∪R) : q∈F :=
    domain (Finset.mem_union_left _ (Finset.union_subset_union g.removal.subset
      (Finset.Subset.refl _) hq))
  have lo (q) (hq : q∈mid_) : q∈F :=
    upper _ (upperVertices_subset _ (mem_upperChain.mp (List.mem_filter.mp hq).1))
  have hi (q) (hq : q∈news_) : q∈F := by
    have hit : q∈newSet_∪R∪U :=
      upperVertices_subset _ (mem_upperChain.mp (List.mem_filter.mp hq).1)
    exact (Finset.mem_union.mp hit).elim (upper q) (fun far => domain (Finset.mem_union_right _ far))
  have after : Index D (x'.movedTo v.heap) y' slots F :=
    fun q hq => (frame.indexed (ready q hq)).1
  have a : Vacant D slots A := by
    intro q hq mem
    have seen := lo _ (reports.lower.data ▸ List.mem_map_of_mem hq)
    exact ((frame.indexed (ready _ seen)).2 _ mem).1 (List.mem_map_of_mem hq)
  have b : Vacant D slots B := by
    intro q hq mem
    have seen := hi _ (reports.upper.data ▸ List.mem_map_of_mem hq)
    exact ((frame.indexed (ready _ seen)).2 _ mem).2 (List.mem_map_of_mem hq)
  have member := domain (Finset.mem_union_left _ (Finset.mem_union_left _ g.present))
  obtain ⟨down,child,top⟩ := run.nodes pin (ready _ member) frame
  have flags := reports.restore_flags (src:=start_) after lo hi a b rfl rfl rfl rfl down child top act.posted
  refine ⟨fun p hp => restricted_keys.mpr ⟨homes _ hp,((ready _ hp).free _ List.mem_cons_self).1⟩,?_⟩
  intro p hp f field
  have old := act.before.index p hp
  have live := (ready p hp).free _ List.mem_cons_self
  have keep : w.heap.lookup (D.base p)=x.heap.lookup (D.base p) := run.preserve.coords _ old.base
  have same : FingerTree.Code.read w.heap (D.base p) f=FingerTree.Code.read x.heap (D.base p) f := by
    rw [FingerTree.Code.read,keep];rfl
  refine Eq.trans ?_ same
  rcases field with rfl|rfl
  · exact (act.posted.shared frame live).2.2 _ (by decide) (by decide)
  obtain ⟨row,lk,hx,_⟩ := (after p hp).base
  have scalar : FingerTree.Code.read v.heap (D.base p) 0=some (.scalar p.1) :=
    Option.map_eq_some_iff.mpr ⟨row,lk,hx⟩
  exact (flags _ _ scalar).trans (frame.still live _)

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
