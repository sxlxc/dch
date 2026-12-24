module

public import DCH.Hull.ChartSlotArchiveLinks
import Mathlib.Tactic

/-! The actual frame supplied to an abstract carry certificate determines the same successor links as the underlying insertion. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Outer (Block)
open Kinetic.Tournament
open Arena (front)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {d : JoinDelete.Physical.Directory}
  {m w frame : Rows 6} {h j a : ℕ} {tab : Slot.Table h} {ids : List ℕ} {rs : List (Route h)}
  {cache : Cache (Block rep) h} {seed : Block rep} {event : Outer.Birth rep}
  {H : Rows 9} {mate : ℕ → ℕ} {events : List (Outer.Birth rep)} {js : List ℕ}
  {out : Block rep}


open Outer Catalog
variable {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D} {db : Slot.Table (epochHeight j)}

open Buckets (Config)
variable {c : Config}

open IntervalTree.BucketMemory.Native.Historical (Preserves)
open IntervalTree.Sentinels.Symbolic.RecordKeys (Row)
open Merger.Physical.BridgeCode (Script Atom ops assign)
variable {k z : Rows 6} {p : Point} {v : Tagged hs hp j}
  {fb : IntervalTree.Sentinels.Symbolic.RecordKeys.Row}


open Buckets
open Buckets.Lines (Bench Code39)
open IntervalTree.BucketMemory.Native (storage loc_mem)
variable {book book' : Rows 6} {g f : Point → ℕ} {T : TicketBook}
  {r : Option FallbackRow} {s t : Bench} {b : Config} {ln : Lines.Links}


variable {td te : TicketTree.Directory} {xs ys : List ℕ} {P : ℕ}
  {u : Bench} {q : Point} {charge : ℕ}
  {past : Grove.Archived rep j} {L : Finset Point} {K : Rows 9} {next : ℕ → ℕ}
  {d' : JoinDelete.Physical.Directory}


set_option maxRecDepth 4096 in
theorem entry_links (v : Tagged hs hp j) (p : Point) (big : 256≤j) (room : v.data.count+1≤2^(j+1)) (fresh_ : p∉v.data.live)
    (s : Panel) (wait : Waiting v d db ids (handles (panel s)) m w H mate)
    (eq : s.heap=w ∪ frame) (dis : w.Disjoint frame)
    (x : s.reg 0=.scalar p.1) (y : s.reg 1=.scalar p.2)
    (arg : s.reg 32=exponent c p) (handle : s.reg 33=incidence c p)
    (active : c.line (c.tag p))
    {target : Panel} {ticks peak : ℕ} (issued : taggedEntry.Runs s target ticks peak)
    {dst : Rows 6} (heap : target.heap=dst ∪ frame) (sep : dst.Disjoint frame) :
    CardLinks H w dst := by
  let start : Host 24 := Store.base (K:=9) s
  obtain ⟨u,run,ok,xx,yy⟩ := wake_runs start wait eq dis p x y
  let a : Panel := u.extend (Store.extra (R:=26) (K:=9) s)
  have back : panel a=u := by
    have same : (panel a).reg=u.reg := by funext i;fin_cases i <;> rfl
    exact congrArg (fun regs => (⟨regs,u.heap⟩ : Host 24)) same
  have first : Occupied v d db ids (panel a) m w frame H mate := back.symm ▸ ok
  obtain ⟨t,k,z,K,next,d',e,js,go,finish,spared,picked,commands,more,fresh,one,old⟩ :=
    packed_tagged_fresh v p big room fresh_ a first xx yy arg handle active
  have bank := wake.bank_runs (Store.extra (R:=26) (K:=9) s) run
  unfold start at bank
  rw [Store.extend_base] at bank
  have both := Routine.seq_runs 0 bank go
  have same := JoinDelete.Physical.SlotSplice.Scratch.same issued both
  rw [same] at heap
  intro i hi r found
  obtain ⟨u,held,link⟩ := insert_links v p big room fresh_ a first xx yy arg handle active go _ hi _ found
  have off := dis _ (Finmap.mem_of_lookup_eq_some found)
  rw [heap,Finmap.union_comm_of_disjoint sep,Finmap.lookup_union_right off] at held
  exact ⟨u,held,link⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
