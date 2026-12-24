module

public import DCH.Hull.ChartGroupNativeBudget
import Mathlib.Tactic

/-! The two linked lists in a command determine exactly the ticket and chunk order of its symbolic publication. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Native
open PointerMachine HeapFrame Parametric Kinetic
open Merger.Physical.BridgeCode (Script Atom ops assign load)
open scoped Classical


open Slot.Primary (Root Present)
open Merger.Physical (Extends)
open JoinDelete.Physical.JoinFork (twoLevels)
open Outer (Block)
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J L : Rows 9} {a b i : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {x y root : Cell} {xs ys zs : List Cell} {l r out : Block rep} {bs : List (Block rep)}

variable {m k : Rows 6} {e : RecordFields.Extra 3}
  {s : Group.Mem} {p : Slot.Payload}

open Kinetic.Tournament
variable {h j : ℕ} {tab : Slot.Table h} {ids : List ℕ} {rs : List (Route h)}
  {cache : Cache (Block rep) h} {seed : Block rep} {event : Outer.Birth rep}

open Arena (front)
variable {js : List ℕ} {events : List (Outer.Birth rep)} {stop_ history : Word}

open Merger.Physical (Cell Chain head)
open Outer
variable {ps qs acc : List Point} {pt : Point} {s t u : Registers} {w' : Word}

variable {cs : List Change} {c : Change} {after_ : Word}

open Outer.Catalog IntervalTree Maintenance

/-- Semantics of a queued bulk publication. The consumer has the
epoch chunk size, and resolves point addresses through the ticket registry. -/
def asCall (h : ℕ) (tag : Point → ℕ) (pair : Change) : SCall :=
  .publish (pair.1.map tag)
    (Sentinels.Symbolic.describe none none (packList h pair.2)).ret

theorem retired_ids (tag : Point → ℕ) (z : Promotion) :
    retiredHandles tag z = ((z.old.map (fun cs => cs.flatMap Piece.points)).flatten).map tag := by
  simp only [retiredHandles,List.map_flatten,List.map_map,Function.comp_def,List.map_flatMap]
  rfl

theorem shape (base h : ℕ) (pos : 0<h) (xs : List Point) :
    (Catalog.build base h xs).ret.born.map Piece.points=packList h xs :=
  (pieces_spec base _ (fun c m => List.ne_nil_of_length_pos ((packList_spec h pos xs).2 c m).1)).1

theorem publication_calls (h : ℕ) (pos : 0<h) (tag : Point → ℕ)
    {dep : ℕ} (table : Cache Catalog.Tree dep) (base : ℕ) (tree : Catalog.Tree)
    (rs : Buckets (Route dep)) (es : List (Birth rep))
    (paired : (Catalog.publish h table base tree rs es).changes.Forall₂ (Matched h) es) :
    (Catalog.publish h table base tree rs es).changes.map (Promotion.symbolic tag) =
      (es.map changeOf).map (asCall h tag) := by
  induction es generalizing base tree rs with
  | nil => cases rs <;> rfl
  | cons b es ih =>
    cases rs with
    | nil => cases paired
    | cons q rs =>
      let made := (Catalog.build base h b.chain).ret
      let z : Promotion := ⟨b.rank,(Catalog.collect (tree::q.map table.get)).ret,made⟩
      let rest := Catalog.publish h table made.next made.tree rs es
      change List.Forall₂ _ (z::rest.changes) _ at paired
      cases paired with
      | cons same tail =>
        refine congrArg₂ List.cons ?_ (ih made.next made.tree rs tail)
        change z.symbolic tag=asCall h tag (changeOf b)
        unfold Promotion.symbolic symbolicReports
        rw [retired_ids,same.2.1]
        have issued : z.issued.born.map Piece.points=packList h b.chain := shape base h pos b.chain
        rw [issued];rfl

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Native
