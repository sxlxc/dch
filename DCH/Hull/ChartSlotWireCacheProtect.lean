module

public import DCH.Hull.ChartSlotWireMountedTables
import Mathlib.Tactic

/-! The complete old occurrence path is disjoint from both new source tables. This frames both caches even when many older mergers lie below this join. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire
open PointerMachine HeapFrame JoinDelete.Physical
open Merger.Physical (Extends)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SourceSplice (setField set_keys set_read Thread)
open scoped Classical


variable {H K J : Rows 9} {s t u : Machine} {L R A B X Y Z : List Vertex}
  {x y : Vertex} {d : JoinDelete.Physical.Directory} {i j k n : ℕ} {side : Bool}

open Descent (Protected)
open Merger.Physical (Cell)
variable {S T : Finset Point} {l r child leaf root dir : ℕ}
  {base node : ℕ} {rows : List ℕ}

theorem prior (ok : Vertical H base node i n) (ext : Extends H K)
    (fresh : ∀a∈rows,a∉H.keys) : Protected K rows i n := by
  induction ok with
  | @leaf node i here top terminal =>
    obtain ⟨_,lk,_⟩ := Option.map_eq_some_iff.mp terminal.one
    exact .done (Merger.Physical.SourceSplice.Extends.read ext here.level)
      (fun hi => fresh _ hi (Finmap.mem_of_lookup_eq_some lk))
  | @push node i j child n here top link port below ih =>
    obtain ⟨_,lk,_⟩ := Option.map_eq_some_iff.mp below.origin.1.level
    exact .next (Merger.Physical.SourceSplice.Extends.read ext link)
      (fun hi => fresh _ hi (Finmap.mem_of_lookup_eq_some lk)) ih

theorem shorter {a b} (path : Vertical K base node i n)
    (below : Vertical K a b j k) (link : word K i 5=some (.ptr j)) : n=k+1 := by
  cases path with
  | leaf _ _ end_ => rw [word,end_.end_] at link;cases link
  | push _ _ next _ down =>
    have id_ := Word.ptr.inj (Option.some.inj (link.symm.trans next))
    cases id_
    exact congrArg Nat.succ (down.unique below)

def Mounted.privateRows (q : Mounted H K d S T A B l r child leaf root) :=
  q.fork.lowerCache.rows++q.fork.upperCache.rows

theorem Mounted.fresh (q : Mounted H K d S T A B l r child leaf root) :
    ∀a∈q.privateRows,a∉H.keys := by
  intro a ha
  exact q.fresh_ _ (q.private_ ha)

theorem Mounted.lowProtected (q : Mounted H K d S T A B l r child leaf root)
    (lhs : Paths H l A) (rhs : Paths H r B) (hx : x∈q.fork.lower)
    (path : Vertical K base node x.addr n) : Protected K q.privateRows x.addr n := by
  obtain ⟨side,_,z,hz,_,ptr⟩ := (q.low _ hx).1
  have post (a : ℕ) (old : ∃m,Vertical H z.base a z.addr m) :
      Protected K q.privateRows x.addr n := by
    obtain ⟨m,start⟩ := old
    have down := (Above.extend q.extends_).path start
    have eq := shorter path down ptr
    rw [eq]
    obtain ⟨_,rd,_⟩ := Option.map_eq_some_iff.mp start.origin.1.level
    exact .next ptr (fun hit => q.fresh _ hit (Finmap.mem_of_lookup_eq_some rd))
      (prior start q.extends_ q.fresh)
  cases side
  · exact post l (lhs _ hz)
  · exact post r (rhs _ hz)

theorem Mounted.protected_ (q : Mounted H K d S T A B l r child leaf root)
    (lhs : Paths H l A) (rhs : Paths H r B) (hx : x∈q.fork.upper)
    (path : Vertical K base node x.addr n) : Protected K q.privateRows x.addr n := by
  obtain ⟨side,_,z,hz,_,ptr⟩ := (q.high _ hx).1
  cases side
  · have sep : z.addr∉q.privateRows :=
      fun hi => q.fork.cacheApart hi (List.mem_map_of_mem (List.mem_append_left _ hz))
    cases path with
    | leaf _ _ end_ => rw [word,end_.end_] at ptr;cases ptr
    | push _ _ down _ below =>
      have id_ := Word.ptr.inj (Option.some.inj (ptr.symm.trans down))
      cases id_
      exact .next ptr sep (q.lowProtected lhs rhs hz below)
  · cases hz

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire
