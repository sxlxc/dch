module

public import DCH.Hull.ChartSlotOwnerPinDescent
import Mathlib.Tactic

/-! Each occurrence has one unit for its final descent. A vertical traversal consumes distinct occurrences whose permanent base is being retired. A later insertion at identical coordinates still uses a freshly allocated base. -/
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

variable {K J : Rows 9} {d' : JoinDelete.Physical.Directory} {S T : Finset Point}
  {b node i n : ℕ} {z : Rows 6}

/-- We count retired occurrences, including those on earlier, superseded roots.
A historical occurrence never re-enters the live set. -/
def dormant (H : Rows 9) (d : JoinDelete.Physical.Directory) (S : Finset Point) :=
  H.keys.filter fun i => ∃b node,Occurrence H b node i ∧ ∀q∈S,d.base q≠b

def reserve (w : Rows 6) (H : Rows 9) (d : JoinDelete.Physical.Directory) (S : Finset Point) :=
  w.keys.card - (dormant H d S).card

theorem reserve_le (w : Rows 6) (H : Rows 9) (d : JoinDelete.Physical.Directory)
    (S : Finset Point) : reserve w H d S ≤ w.keys.card :=
  Nat.sub_le ..

theorem dormant_small (pk : Packed H w mate) : (dormant H d S).card ≤ w.keys.card := by
  apply Finset.card_le_card
  intro i hi
  obtain ⟨_,_,_,occ,_⟩ := Finset.mem_filter.mp hi
  obtain ⟨row,rd,_⟩ := Option.map_eq_some_iff.mp occ.payload
  obtain ⟨_,hit,_⟩ := (pk.at_ _ _ rd).low
  exact Finmap.mem_of_lookup_eq_some hit

def Survives (H K : Rows 9) : Prop :=
  ∀b node i, Occurrence H b node i → Occurrence K b node i

theorem routed_survives {a t : Tagged hs hp j} {e : Slot.Table (epochHeight j)}
    {k : Rows 6} (r : Routed a t db e m k H K slot) : Survives H K := by
  obtain ⟨J,add,_,safe⟩ := r.rows
  exact fun _ _ _ ok => safe.vertical.occurrence ((Above.extend add).occurrence ok)

theorem dormant_insert (keep : Survives H K) (same : ∀q∈S,d'.base q=d.base q)
    (fresh : d'.base p∉H) :
    dormant H d S ⊆ dormant K d' (insert p S) := by
  intro i hi
  obtain ⟨_,b,node,occ,old⟩ := Finset.mem_filter.mp hi
  have later := keep _ _ _ occ
  obtain ⟨_,rd,_⟩ := Option.map_eq_some_iff.mp later.payload
  refine Finset.mem_filter.mpr ⟨Finmap.mem_of_lookup_eq_some rd,_,_,later,?_⟩
  intro q hq
  rcases Finset.mem_insert.mp hq with rfl|h
  · obtain ⟨_,x⟩ := occ.baseRow
    obtain ⟨_,r,_⟩ := Option.map_eq_some_iff.mp x
    exact fun eq => fresh (eq.symm ▸ Finmap.mem_of_lookup_eq_some r)
  · rw [same _ h];exact old _ h

theorem reserve_insert (pk : Packed K z mate) (keep : Survives H K)
    (same : ∀q∈S,d'.base q=d.base q) (fresh : d'.base p∉H)
    {k : ℕ} (size : z.keys.card ≤ w.keys.card + k) :
    reserve z K d' (insert p S) ≤ reserve w H d S + k := by
  have small := dormant_small (d:=d') (S:=insert p S) pk
  have le := Finset.card_le_card (dormant_insert keep same fresh)
  unfold reserve;omega

theorem path_cells (path : Vertical H b node i n) :
    ∃xs : Finset ℕ,xs.card=n+1 ∧ ∀a∈xs,∃owner k,k≤n ∧ Vertical H b owner a k := by
  induction path with
  | @leaf root slot cell top last =>
    exact ⟨{slot},by simp,fun a h => by obtain rfl := Finset.mem_singleton.mp h
                                        exact ⟨_,0,le_rfl,.leaf cell top last⟩⟩
  | @push root slot child below m cell top link port tail ih =>
    obtain ⟨xs,size,at_⟩ := ih
    have head : Vertical H b root slot (m+1) := .push cell top link port tail
    have miss : slot∉xs := by
      intro h
      obtain ⟨_,_,le,q⟩ := at_ slot h
      have eq := q.unique head
      omega
    refine ⟨insert slot xs,by rw [Finset.card_insert_of_notMem miss,size],?_⟩
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl|rest
    · exact ⟨_,_,le_rfl,head⟩
    · obtain ⟨u,k,le,q⟩ := at_ _ rest
      exact ⟨u,k,by omega,q⟩

theorem dormant_erase (keep : Survives H K)
    (path : Vertical H (d.base p) node i n)
    (live : p∈S) (distinct : ∀q∈S.erase p,d.base q≠d.base p) :
    (dormant H d S).card + (n+1) ≤ (dormant K d (S.erase p)).card := by
  obtain ⟨xs,size,at_⟩ := path_cells path
  have sep : Disjoint (dormant H d S) xs := by
    refine Finset.disjoint_left.mpr ?_
    intro a ha hit
    obtain ⟨_,_,_,occ,off⟩ := Finset.mem_filter.mp ha
    obtain ⟨_,_,_,other⟩ := at_ _ hit
    exact off _ live (Word.ptr.inj (Option.some.inj (other.origin.1.payload.symm.trans occ.payload)))
  rw [←size,←Finset.card_union_of_disjoint sep]
  apply Finset.card_le_card
  intro a ha
  apply Finset.mem_filter.mpr
  rcases Finset.mem_union.mp ha with old|new_
  · obtain ⟨_,_,_,occ,off⟩ := Finset.mem_filter.mp old
    have later := keep _ _ _ occ
    obtain ⟨_,rd,_⟩ := Option.map_eq_some_iff.mp later.payload
    exact ⟨Finmap.mem_of_lookup_eq_some rd,_,_,later,fun q hq => off _ (Finset.mem_of_mem_erase hq)⟩
  · obtain ⟨_,_,_,other⟩ := at_ _ new_
    have later := keep _ _ _ other.origin.1
    obtain ⟨_,rd,_⟩ := Option.map_eq_some_iff.mp later.payload
    exact ⟨Finmap.mem_of_lookup_eq_some rd,_,_,later,distinct⟩

theorem reserve_erase (pk : Packed K z mate) (keep : Survives H K)
    (path : Vertical H (d.base p) node i n)
    (live : p∈S) (distinct : ∀q∈S.erase p,d.base q≠d.base p)
    {k : ℕ} (size : z.keys.card ≤ w.keys.card+k) :
    n+1+reserve z K d (S.erase p) ≤ reserve w H d S + k := by
  have small := dormant_small (d:=d) (S:=S.erase p) pk
  have le := dormant_erase keep path live distinct
  unfold reserve;omega

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
