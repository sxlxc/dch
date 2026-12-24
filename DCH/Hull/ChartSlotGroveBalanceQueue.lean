module

public import DCH.Hull.ChartSlotGroveBalanceJournal
import Mathlib.Tactic

/-! Equal weights at the head of the physical carry queue after any number of pairings. -/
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

namespace Balance
open IntervalTree
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Buckets (Config)
variable {c : Config} {p : Point} {v : Tagged hs hp j} {s : Desk}
  {g : Point → ℕ} {book next after : Rows 6} {slot : Word} {ps : List Point}



/-- During a round, unprocessed inputs precede the twice-as-heavy
outputs. A power of two in input units rules out a mixed pair. -/
def PairedQueue (xs : List ℕ) :=
  ∃n r s k : ℕ,xs=List.replicate r n ++ List.replicate s (n+n) ∧ r+2*s=2^k

theorem double (n r s k : ℕ) (len : r+2+2*s=2^k) :
    PairedQueue (List.replicate r n ++ List.replicate s (n+n) ++ [n+n]) := by
  refine ⟨n,r,s+1,k,?_,by omega⟩
  rw [List.append_assoc, List.replicate_add s 1]
  rfl

theorem PairedQueue.step {x y : ℕ} {xs : List ℕ} (ok : PairedQueue (x::y::xs)) :
    x=y ∧ PairedQueue (xs++[x+y]) := by
  obtain ⟨n,r,s,k,rows,count⟩ := ok
  cases r with
  | zero =>
    simp only [List.replicate_zero,List.nil_append] at rows
    match s with
    | 0 | 1 => simp [List.replicate_succ] at rows
    | s+2 =>
      simp only [List.replicate_succ,List.cons.injEq] at rows
      obtain ⟨rfl,rfl,rfl⟩ := rows
      cases k with
      | zero => rw [pow_zero] at count;omega
      | succ k =>
        rw [pow_succ] at count
        refine ⟨rfl,?_⟩
        simpa using double (n+n) s 0 k (by omega)
  | succ r =>
    cases r with
    | zero =>
      have h := congrArg List.length rows
      simp only [List.length_cons,List.length_append,List.length_replicate] at h
      cases k with
      | zero => rw [pow_zero] at count;omega
      | succ k => rw [pow_succ] at count;omega
    | succ r =>
      simp only [List.replicate_succ,List.cons_append,List.cons.injEq] at rows
      obtain ⟨rfl,rfl,rfl⟩ := rows
      exact ⟨rfl,double _ r s k count⟩

def Aligned (xs : List (Block rep)) := PairedQueue (xs.map BlockState.Store.weight)

theorem initial {e : Outer.Birth rep} {k : ℕ} (same : EvenInputs e)
    (len : e.inputs.length=2^k) : Aligned e.inputs := by
  obtain ⟨n,weights⟩ := same
  refine ⟨n,e.inputs.length,0,k,?_,by omega⟩
  simp only [List.replicate_zero,List.append_nil]
  have eq : e.inputs.map BlockState.Store.weight=e.inputs.map (fun _ => n) :=
    List.map_congr_left weights
  rw [eq,List.map_const']

theorem advance (hs : Merger.Spec op rep φ C) {l r : Block rep} {xs : List (Block rep)}
    (ok : Aligned (l::r::xs)) :
    l.weight=r.weight ∧ Aligned (xs++[((BlockState.primary hs).join l r).ret]) := by
  have h := PairedQueue.step (x:=l.weight) (y:=r.weight) (xs:=xs.map BlockState.Store.weight) ok
  refine ⟨h.1,?_⟩
  unfold Aligned
  rw [List.map_append,List.map_singleton]
  have eq : ((BlockState.primary hs).join l r).ret.weight=l.weight+r.weight :=
    (BlockState.primary hs).join_weight _ _
  rw [eq]
  exact h.2

end Balance
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
