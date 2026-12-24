module

public import DCH.Hull.ChartSlotOwnerMint
import Mathlib.Tactic

/-! Write one slot root on the packed heap after a primary deletion. Its rank, all other slots and all other roots survive. -/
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

namespace Owner
open IntervalTree
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Buckets (Config)
variable {c : Config} {p : Point} {v : Tagged hs hp j} {s : Desk}
  {g : Point → ℕ} {book next after : Rows 6} {slot : Word} {ps : List Point}

variable {i : ℕ} {u : Primary.Record} {r : Route (epochHeight j)} {t : Host 24}
  {z k : Rows 6} {K : Rows 9} {wrd : Word}

def change (m : Rows 6) (i : ℕ) (u : Primary.Record) (wrd : Word) :=
  m.insert i (low (Function.update u 2 wrd))
def replaceAt (H : Rows 9) (i : ℕ) (u : Primary.Record) (wrd : Word) :=
  H.insert i (Function.update u 2 wrd)

theorem replace_track (rank : Over m H) (hit : m.lookup i=some (low u))
    (wrd : Word) :
    FrameChange m (change m i u wrd) H (replaceAt H i u wrd) := by
  have mem := Finmap.mem_of_lookup_eq_some hit
  constructor
  · intro j hj
    rw [project_lookup]
    by_cases eq : j=i
    · subst j;rw [replaceAt,change,Finmap.lookup_insert,Finmap.lookup_insert];rfl
    · rw [replaceAt,change,Finmap.lookup_insert_of_ne _ eq,Finmap.lookup_insert_of_ne _ eq,
        ← project_lookup]
      exact rank j ((Finmap.mem_insert.mp hj).resolve_left eq)
  · intro j _ miss
    have ne : j≠i := fun h => miss (h.symm ▸ mem)
    exact ⟨fun hj => miss ((Finmap.mem_insert.mp hj).resolve_left ne),Finmap.lookup_insert_of_ne _ ne⟩

theorem replace_shield (link : H.lookup i=some u) (serial_ : u 1=.scalar a) (wrd : Word) :
    Shield H (replaceAt H i u wrd) := by
  constructor
  · intro j v hit _
    by_cases same : j=i
    · subst j;rw [link] at hit;cases Option.some.inj hit
      exact ⟨_,Finmap.lookup_insert _,rfl,rfl⟩
    exact ⟨_,(Finmap.lookup_insert_of_ne _ same).trans hit,rfl,rfl⟩
  · intro j v hit exp
    have ne : j≠i := by
      intro eq;subst j;rw [link] at hit;cases Option.some.inj hit
      exact exp.1 _ serial_
    exact (Finmap.lookup_insert_of_ne _ ne).trans hit
  · intro j v hit _
    by_cases same : j=i
    · subst j;rw [link] at hit;cases Option.some.inj hit
      exact ⟨_,Finmap.lookup_insert _,rfl,rfl⟩
    exact ⟨_,(Finmap.lookup_insert_of_ne _ same).trans hit,rfl,rfl⟩

theorem replace_open (op_ : Opened H ((t.reg) ∘ reg)) (link : H.lookup i=some u)
    (ready : Lift.Live H wrd) :
    Opened (replaceAt H i u wrd) (t.reg ∘ reg) := by
  refine ⟨op_.1.put _ (fun j => ?_),?_⟩
  · by_cases eq : j=2
    · subst j;rw [Function.update_self];exact ready
    · rw [Function.update_of_ne eq];exact op_.1 _ _ link _
  · exact fun j a ptr => Finmap.mem_insert.mpr (.inr (op_.2 j a ptr))

theorem replace_state (ok : Occupied v d db ids t m w frame H mate)
    (mem : r∈v.data.frame.epoch.head.ranks.flatten)
    (hit : m.lookup (db.addr r)=some (low u))
    (link : H.lookup (db.addr r)=some u) (wrd : Word) :
    let k := change m (db.addr r) u wrd
    let K := replaceAt H (db.addr r) u wrd
    Blocks.State v db ids (slotBank (window t K) k) k ∧
      FrameChange m k H K ∧ Shield H K ∧ (content k db r).block=wrd ∧
      ∀a∈v.data.frame.epoch.head.ranks.flatten,a≠r → content k db a=content m db a := by
  let row := low (Function.update u 2 wrd)
  let k := change m (db.addr r) u wrd
  let x := Slot.Payload.atRow row
  have patch : Blocks.Rewrite m k [db.addr r] := Blocks.Rewrite.patch hit rfl
  have known := ok.state.ready.rank.names _ mem
  obtain ⟨_,rd,num⟩ := ok.state.ready.pool.table.read _ known
  rw [hit] at rd;cases Option.some.inj rd
  have stable : Slot.Stable db ids m k := by
    have eq : x.write (low u)=row := by funext j;fin_cases j <;> rfl
    have res := Slot.Payload.stable ok.state.ready.pool.table ok.state.ready.separated known hit x
    rw [eq] at res;exact res
  have state := ok.state.payloads (frame:=∅) stable patch.keys.symm (patch.keep ok.state.ready.release)
  refine ⟨state_heap state rfl,replace_track ok.rank hit wrd,replace_shield link num wrd,?_,?_⟩
  · simp [Group.content,change,Slot.Payload.atRow,low]
  · intro a ha ne
    have diff := fun e : db.addr a=db.addr r =>
      ne (ok.state.ready.pool.table.inj (ok.state.ready.rank.names _ ha) known e)
    simp only [Group.content,change,Finmap.lookup_insert_of_ne _ diff]

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
