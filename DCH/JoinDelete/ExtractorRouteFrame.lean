module

public import DCH.JoinDelete.ExtractorRouteRun
public import DCH.JoinDelete.ExtractorRepublish
public import DCH.Merger.Machine.ScanPivotNativeSuspendBases
import Mathlib.Tactic

/-! Rebinding the current caller frame while retaining the same manager and channel state. -/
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

/-- A logical projection used to express the frame rule. No rows are
copied or scanned when the caller passes in a new packet. -/
def outside (dir l r : ℕ) (w : History.State) (i : ℕ) :=
  History.External dir l r w.a w.b w.input w.loc i

def caller (dir l r : ℕ) (w : History.State) : Storage :=
  Finmap.keysLookupEquiv.symm
    ⟨⟨w.heap.keys.filter (outside dir l r w),
      fun i => if outside dir l r w i then w.heap.lookup i else none⟩,
      fun i => by by_cases hit : outside dir l r w i <;>
        simp [hit,Finmap.lookup_isSome,Finmap.mem_keys]⟩

theorem caller_keys : i∈(caller dir l r w).keys ↔ i∈w.heap.keys ∧ outside dir l r w i := by
  simp [caller]

theorem caller_lookup (off : outside dir l r w i) : (caller dir l r w).lookup i=w.heap.lookup i := by
  simp [caller,off]

theorem caller_ext : Extends (caller dir l r w) w.heap := by
  intro i row lk
  rw [caller_lookup (caller_keys.mp (Finmap.mem_of_lookup_eq_some lk)).2] at lk
  exact lk

theorem Ready.widen (ok : Ready D h dir l r w b book) :
    Ready D (caller dir l r w) dir l r w b book :=
  ⟨⟨ok.physical.resident,caller_ext,fun _ hi => (caller_keys.mp hi).2,ok.physical.slots⟩,ok.routing⟩

theorem Ready.outside_free (ok : Ready D h dir l r w b book) (off : i∉w.heap.keys) :
    outside dir l r w i :=
  external_of_transfer ok.physical.resident off

theorem Ready.base_free (ok : Ready D h dir l r w b book) (payload : Base w.heap x) (dir_ne : x.base≠dir) :
    outside dir l r w x.base := by
  obtain ⟨reg,es,ready,names⟩ := ok.physical.resident.1.expose
  have left := ArenaEdit.separated payload ready.roots.leftSource
  have right := ArenaEdit.separated payload ready.roots.rightSource
  have bad (j v) (ptr : FingerTree.Code.read w.heap j 0=some (.ptr v)) : x.base≠j := by
    intro eq
    obtain ⟨row,lk,x0,_⟩ := payload
    rw [←eq] at ptr
    simp [FingerTree.Code.read,lk,x0] at ptr
  refine ⟨?_,?_,?_⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at left right ⊢
    tauto
  · simp only [List.mem_cons,addresses,List.map_append,List.mem_append] at left right ⊢
    tauto
  · intro q hq
    have mem := points_of_ready ready hq
    obtain ⟨e,he,_,addr⟩ := ready.item mem
    obtain ⟨v,valid⟩ := (ready.refs e he).1
    rw [←names _ mem,←addr]
    exact Ne.symm (bad _ v valid.primary)

theorem Ready.packet_rows (ok : Ready D h dir l r w b book)
    (chain : Chain w.heap 1 xs) (fresh : ∀i∈xs.map Cell.addr,outside dir l r w i)
    (roots : ∀c∈xs,c.base≠dir) : Chain (caller dir l r w) 1 xs := by
  induction xs with
  | nil => trivial
  | cons c xs ih =>
    obtain ⟨row,lk,base,hd,point,tail⟩ := chain
    have look := caller_lookup (fresh c.addr (List.mem_cons_self ..))
    have place := caller_lookup (ok.base_free point (roots c List.mem_cons_self))
    obtain ⟨v,rd,px,py⟩ := point
    exact ⟨row,look.trans lk,base,hd,⟨v,place.trans rd,px,py⟩,
      ih tail (fun i hi => fresh i (.tail _ hi)) (fun x hx => roots x (.tail _ hx))⟩

theorem Ready.receive (ok : Ready D h dir l r w b book)
    (ch : Chain w.heap 1 xs) (pts : xs.map Cell.point=L)
    (bases : ∀x∈xs,x.base=D.base x.point)
    (fresh : ∀i∈xs.map Cell.addr,outside dir l r w i)
    (dis : ∀p∈L,D.base p≠dir) :
    Packet D (caller dir l r w) L (head xs) := by
  refine ⟨xs,rfl,ok.packet_rows ch fresh ?_,pts,bases⟩
  intro x hx
  rw [bases _ hx]
  exact dis _ (pts ▸ List.mem_map_of_mem hx)

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
