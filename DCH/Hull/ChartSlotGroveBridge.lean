module

public import DCH.Hull.ChartSlotGroveProbe
import Mathlib.Tactic

/-! The two new stack words are strictly above all the cells used to invoke the lower subtree. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Merger.Physical.SourceSplice (Thread)
open Outer (Block)
open scoped Classical
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K L D : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {bs : List (Block rep)} {ranks pool : Finset ℕ}
  {A B X : List Merger.Physical.Cell} {S T : Finset Point}
  {q : Wire.Mounted H J d S T A B i j child leaf root}


open Wire (pair Mounted)
open Merger.Physical.SharedHandle.Alignment (locate)
open Merger.Physical (Cell)
variable {p : Point} {x y z : Merger.Physical.Cell} {n a : ℕ} {side : Bool}


open Merger.Physical.SourceSplice (setField set_keys set_read)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Descent (Machine Untouched marker Search)
open Lift (Kept)
variable {s t u : Machine} {m k frame : Rows 6} {mate : ℕ → ℕ}
  {base : ℕ}

theorem back_link (v : Vertical H base node i n) (prev : Word) :
    Backlinks H (setField H i 4 prev) (n+1) ∧
    FingerTree.Code.read (setField H i 4 prev) i 4=some prev := by
  obtain ⟨r,rd,ptr⟩ := Option.map_eq_some_iff.mp v.origin.1.payload
  have live := Finmap.mem_of_lookup_eq_some rd
  refine ⟨⟨set_keys ..,?_,?_⟩,by rw [set_read live,ite_eq_left ⟨rfl,rfl⟩]⟩
  · intro j f ne;rw [set_read live,ite_eq_right (fun e => ne e.2)]
  · intro a
    by_cases eq : a=i
    · subst a;exact .inr ⟨base,node,n,by omega,v⟩
    · exact .inl (by rw [setField,rd];exact Finmap.lookup_insert_of_ne _ eq)

theorem set_off (more : Extends H J) (fresh : i∉H.keys) :
    Extends H (setField J i 4 w) := by
  intro a r rd
  have ne : a≠i := fun eq => fresh (eq ▸ Finmap.mem_of_lookup_eq_some rd)
  unfold setField
  split
  · exact more _ _ rd
  · rw [Finmap.lookup_insert_of_ne _ ne];exact more _ _ rd

namespace Layer

variable (v : Layer hs ranks d p H)

def stack (J : Rows 9) (prev : Word) :=
  setField (setField J v.x.addr 4 prev) v.y.addr 4 (.ptr v.x.addr)

theorem below (more : Extends H J) : Extends v.prior (v.stack J w) := by
  apply set_off
  · apply set_off (v.pair.extends_.trans more)
    exact v.pair.fresh_ _ (v.pair.upper (List.mem_map_of_mem v.top))
  · exact v.pair.fresh_ _ (v.pair.lower (List.mem_map_of_mem v.middle))

theorem mid_path (tail : Trail hs ranks d p v.prior v.nodeOf v.z n v.chosen.lines) :
    Vertical H (d.base p) v.child v.y.addr (2*n+1) := by
  have lower := Wire.ancestor v.pair.lowerLevel (fun _ h => (v.pair.low _ h).2) v.middle
  have via : Wire.word H v.child (if v.side then 4 else 3)=some (.ptr v.nodeOf) := by
    unfold nodeOf
    cases v.side <;> exact Option.map_eq_some_iff.mpr ⟨_,v.pair.lowerLevel.data,rfl⟩
  exact .push v.mid_level lower v.fromMiddle ((v.pair.location_low v.middle).portal v.side via)
    ((Above.extend v.pair.extends_).path tail.path)

theorem distinct (tail : Trail hs ranks d p v.prior v.nodeOf v.z n v.chosen.lines) :
    v.y.addr≠v.x.addr := by
  have mid := v.mid_path tail
  intro eq;rw [eq] at mid
  have := mid.unique (v.path tail.path)
  omega

end Layer

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
