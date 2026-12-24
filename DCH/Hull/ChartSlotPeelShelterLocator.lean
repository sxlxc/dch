module

public import DCH.Hull.ChartSlotPeelShelterRound
public import DCH.Hull.ChartSlotGroveLiftHandoff
public import DCH.Hull.ChartSlotGroveIndexSoloClosure
public import DCH.Hull.ChartSlotGrovePeerInitial
import Mathlib.Tactic

/-! Preserve active pairs across exporting a new packet and retain every surviving locator. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
open PointerMachine HeapFrame Kinetic JoinDelete.Physical
open Merger.Physical (Extends head)
open Merger.Physical.SourceSplice (Thread setField set_keys set_read Links nextAt build_chain)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SharedHandle (base_copy)
open Merger.Physical.SharedHandle.Retained (read_live)
open Wire (pair Vertex)
open scoped Classical

variable {H J K : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {A B X Y : List Vertex} {S T : Finset Point}
  {x y : Vertex} {lo hi : Word} {s t : Store 16 9} {p : Point}

open Merger.Physical (Base)
open JoinDelete.Physical.ForkPath.Borrowed
open SingletonEdit.Upper (side)
open Wire (Scanned)

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {ranks : Finset ℕ} {v : Layer hs ranks d p H}
  {I : Merger.Inputs} {loc name : Point → ℕ} {dir ll rr : ℕ}
  {P Q U V E F Z W : List Vertex} {skipped : List Point}
  {b a c u : Store 16 9} {w : Word}

local notation "report_" => (packet v.lines p)
local notation "lowerRows" => v.pair.fork.lowerCache
local notation "upperRows" => v.pair.fork.upperCache

open Parametric
open Outer (Block)


variable {L D : Rows 9} {n : ℕ} {out prior : Block rep} {z : Vertex}
  {Sound : Rows 9 → Rows 9 → Finset Point → Prop}


variable {l : Block rep}
open JoinDelete.Physical.JoinFork (extends_mem)
variable {work : ℕ} {xs : List (Finset Point)}

open Descent (Machine Untouched marker Search)
open Lift (Kept)
open SingletonEdit.Join (potential)
variable {src dst end_ : Machine} {m k frame : Rows 6} {mate : ℕ → ℕ}
  {e : Destination hs ranks d p K}

open Upward (reports)

open Upward (price prepaid activation)
open JoinDelete.ReplyPath (remaining credit balance)
variable {coins : ℕ} {a₁ a₂ : ExtractorMove.Mem}

open JoinDelete.ReplyPath (credit)
variable {funds held leftCash rightCash reserve before after : ℕ}
theorem extend_mode
    (q : Wire.Mounted H J d S T A B i j child leaf root)
    (more : Extends J K)
    (mode : Loaded q reserve) :
    Loaded (expand q more) reserve := by
  let now := expand q more
  have copy (a : ℕ) (hi : a∈q.fork.ownedRows) (f : Fin 9) :
      Wire.word K a f=Wire.word J a f :=
    (now.single a hi f).trans (q.single _ hi f).symm
  rcases mode with ⟨cold,budget⟩|active
  · refine .inl ⟨?_,budget⟩
    intro p hp
    exact (copy _ (q.private_ (List.mem_append_left _ (private_addr q.lower_ready
      (List.mem_map_of_mem hp)))) 1).trans (cold _ hp)
  refine .inr ⟨active.1.copy ?_,active.2.copy ?_⟩
  · exact fun _ h f _ => copy _ (q.private_ (List.mem_append_left _
      (private_addr q.lower_ready (List.mem_map_of_mem h)))) f
  exact fun _ h f _ => copy _ (q.private_ (List.mem_append_right _
    (private_addr q.upper_ready (List.mem_map_of_mem h)))) f

theorem InstalledTree.extend (tree : InstalledTree hs ranks d J l node X funds) (more : Extends J K) :
    InstalledTree hs ranks d K l node X funds := by
  cases tree with
  | tip live mem =>
    refine .tip (live.extend more) ?_
    exact ⟨mem.unit,mem.small,fun x hx => Merger.Physical.SourceSplice.Extends.read more (mem.bottom x hx),
      mem.away,mem.detached,fun _ hi => extends_mem more (mem.controller hi),mem.reserve⟩
  | branch points size balanced fork left right apart live index mode supply =>
    exact .branch points size balanced (expand fork more) left right apart (live.extend more) index
      (fun h => extend_mode fork more (mode h)) supply


open Upward (readable)
theorem Ascent.coordinates (path : Ascent hs ranks d p H S n T a₁ a₂ xs work coins)
    (old : Base a₁.heap y) : Base a₂.heap y := by
  induction path with
  | done => exact old
  | more v turn _ ih =>
    obtain ⟨_,m,_,_,kept,call⟩ := turn.record
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,one,_,_,_,fr,_⟩ := call.repaired.records
    obtain ⟨r,rd,hx,hy⟩ := old
    have live : Base m.heap y := ⟨_,kept _ r rd,hx,hy⟩
    exact ih (base_copy (one.coords live) fun f hf => fr.2.2 _ _ (by omega) (by omega))

theorem LinkedJourney.coordinates (journey : LinkedJourney hs ranks d p H node x out n src dst J xs work coins funds)
    (old : Base H y) : Base J y := by
  obtain ⟨t,L,K,e,ys,cost,step_,_,sent,_,_⟩ := journey.path
  obtain ⟨_,done_⟩ := step_.run
  have lower := base_copy old (step_.trace.coordinates done_ old)
  obtain ⟨dst,_,path,_,g,image,fixed⟩ := sent.trace
  obtain ⟨row,rd,hx,hy⟩ := path.coordinates lower
  have here := image.localRow _ _ rd
  rw [fixed _ (Finmap.mem_of_lookup_eq_some lower.choose_spec.1)] at here
  exact ⟨_,here,by rw [row_apply,hx];rfl,by rw [row_apply,hy];rfl⟩

theorem LinkedJourney.stable (journey : LinkedJourney hs ranks d p H node x out n src dst J xs work coins funds)
    {q : Point} (kept : readable d H q) : readable d J q := by
  obtain ⟨r,rd,hx⟩ := Option.map_eq_some_iff.mp kept.1
  have hy : r 1=.scalar q.2 := by simpa [FingerTree.Code.read,rd] using kept.2
  obtain ⟨v,lk,x,y⟩ := journey.coordinates (y:=⟨0,d.base q,q⟩) ⟨r,rd,hx,hy⟩
  exact ⟨Option.map_eq_some_iff.mpr ⟨v,lk,x⟩,Option.map_eq_some_iff.mpr ⟨v,lk,y⟩⟩


end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
