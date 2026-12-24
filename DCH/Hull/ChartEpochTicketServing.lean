module

public import DCH.Hull.ChartEpochTicketLocal
import Mathlib.Tactic

/-! Recover the physical queue in the archive that supports the next command. Masking here chooses a proof footprint and executes no traversal. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
open PointerMachine HeapFrame Parametric Kinetic IntervalTree Outer.Catalog
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {j K : ℕ} {X : Index hp} {mono : Monotone D} {P : Controller hs hp K}


open Buckets (Config Fleet Archive)
open Buckets.Renew
open Buckets.Renew.JournalAdapter (operand localStore Work Preserved duration multiplier)
open Buckets.Batch (atExtra)
open Slot.Primary.Lift
open Sentinels.Symbolic (Report)
open Sentinels.Symbolic.RecordKeys
open BucketMemory.Native.Historical (Preserves)
namespace Terminal

variable {a : State hs baseHeap j} {s t : Work 105} {h frame : Rows 6} {c : Config}
  {f : Fleet} {idx : Buckets.Epoch} {cs : List SCall} {cmd : SCall}
  {ids : List ℕ} {rs : List Sentinels.Symbolic.Report}

open BucketMemory.Native (roomPeak roomCost)
variable {l : ℕ}

variable {A : ArchiveRows} {k : Rows 6} {g : Fleet} {p : Point}
  {fb : Sentinels.Symbolic.RecordKeys.Row} {side : Word}

theorem LocalIndex.prepare {keep : BlockImage j → Prop} (index : LocalIndex c h f idx (s.extra (operand 105 2)) A)
    (old : Registered bank a idx cs ⟨s.extra,h⟩ c f A keep)
    (root : s.extra (operand 105 1)=c.root) :
    Prepared a idx cs s h c f A keep := by
  obtain ⟨q,fb,archive,stable,cut⟩ := index.expand
  obtain ⟨_,_,_,_,_,_,_,w,_,_,row,_,_,_,layout,_,_,off,fixed,_,queue⟩ := old.queue
  have eq : row=fb := Option.some.inj (fixed.cut fb cut)
  subst row
  let all_ := Buckets.PairPage.mask h (c.area f)
  have first : Preserves q all_ := by
    intro i v rd
    unfold all_
    rw [Buckets.PairPage.mask_lookup,
      ite_eq_right (Finset.disjoint_left.mp archive.apart (Finmap.mem_of_lookup_eq_some rd))]
    exact archive.reads _ _ rd
  have second : Preserves w all_ := by
    intro i v rd
    unfold all_
    rw [Buckets.PairPage.mask_lookup,
      ite_eq_right (off i (.inl (Finmap.mem_of_lookup_eq_some rd)))]
    exact layout.read _ _ rd
  have away : Disjoint all_.keys (c.area f) := by
    unfold all_
    rw [Buckets.PairPage.mask_keys]
    exact Finset.sdiff_disjoint
  exact ⟨old,root,all_,fb,cut,Buckets.Enrol.enlarge archive (Buckets.PairPage.mask_keep _ _) first away,
    stable,queue.more second⟩

/-- Representation at the boundary of any nonempty epoch call. The private
registers include the query root, historical navigation and primary bank. -/
structure Serving (a : State hs baseHeap j) (s : Work 105) (h : Rows 6) (c : Config) (f : Fleet)
    (A : ArchiveRows) : Prop where
  active : bank.Active a ⟨s.extra,h⟩ c f A
  root : s.extra (operand 105 1)=c.root
  index : LocalIndex c h f a.data.idx (s.extra (operand 105 2)) A

theorem Serving.read (old : Serving a s h c f A) : Preserves A.rows h := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,saved,_⟩ := old.active
  exact saved.read

theorem Serving.layer (old : Serving a s h c f A) :
    Layer mutableBase j a.data.idx a.book.tag (Arena.project h) (s.extra (operand 105 1)) := by
  obtain ⟨_,_,archive,_⟩ := old.index.expand
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,layout,_⟩ := old.active
  have layer_ := archive.index.layer
  rw [layout.ranks.names.level,layout.ranks.tag] at layer_
  rw [old.root]
  exact layer_

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
