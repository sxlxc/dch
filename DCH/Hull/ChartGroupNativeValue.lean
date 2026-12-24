module

public import DCH.Hull.ChartGroupVisit
public import DCH.Hull.ChartSlotJoin
import Mathlib.Tactic

/-! A queue value is a live primary handle in field three. Writing a
computed handle preserves all root chains, which read fields zero,
one, two and eight. -/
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

def patch (H : Rows 9) (i : ℕ) (v : Fin 9 → Word) (w : Word) :=
  H.insert i (Function.update v 3 w)

theorem patch_read (hit : H.lookup i=some v) (j : ℕ) (f : Fin 9) (ne : f≠3) :
    FingerTree.Code.read (patch H i v w) j f=FingerTree.Code.read H j f := by
  by_cases eq : j=i
  · subst j
    simp [FingerTree.Code.read,patch,hit,Function.update_of_ne ne]
  · simp [FingerTree.Code.read,patch,Finmap.lookup_insert_of_ne _ eq]

/-- The work queue writes only its pending pair cells. These cannot be
counted headers or occurrences pointing to a coordinate row. -/
structure ScratchWrite (H : Rows 9) (i : ℕ) : Prop where
  slot : ∀b node, ¬Slot.Primary.Occurrence H b node i
  header : ¬Slot.Primary.Ancestor H i

def updateRoot {S : Finset Point} {z : Word} (q : Root d H S z)
    (hit : H.lookup i=some v) (w : Word) (safe : ScratchWrite H i) : Root d (patch H i v w) S z where
  node := q.node
  cells := q.cells
  handle := q.handle
  thread := ⟨q.thread.forward.copy (fun _ _ => patch_read hit _ _ (by decide)),
    q.thread.backward.copy (fun _ _ => patch_read hit _ _ (by decide)),q.thread.unique,
    q.thread.cells.edit hit (by decide) (by decide) (.inl (by decide)) w⟩
  hull := ⟨q.hull.chain.edit hit (by decide) (by decide) (.inl (by decide)) w,
    q.hull.points,q.hull.handles⟩
  count := (patch_read hit _ _ (by decide)).trans q.count
  vertical := by
    have more : Slot.Primary.Above id H (patch H i v w) := by
      have unchanged {a f x} (diff : a≠i) (rd : FingerTree.Code.read H a f=some x) :
          FingerTree.Code.read (patch H i v w) a f=some x := by
        rw [FingerTree.Code.read,patch,Finmap.lookup_insert_of_ne _ diff];exact rd
      refine ⟨fun _ _ rd => (patch_read hit _ _ (by decide)).trans rd,?_,?_,?_⟩
      · intro b node a occ _ _ rd
        rw [Slot.Primary.adjusted_id]
        exact unchanged (a:=a) (fun eq => safe.slot _ _ (eq ▸ occ)) rd
      · intro node top _ _ rd
        rw [Slot.Primary.adjusted_id]
        exact unchanged (a:=node) (fun eq => safe.header (eq ▸ top)) rd
      · intro _ _ _ here _ _ back
        exact ⟨(patch_read hit _ _ (by decide)).trans here,(patch_read hit _ _ (by decide)).trans back⟩
    exact more.paths q.vertical

def Value (d : JoinDelete.Physical.Directory) (H : Rows 9) (x : Cell) (l : Block rep) :=
  Present l ∧ ∃v,H.lookup x.addr=some v ∧ Nonempty (Root d H l.lines (v 3))

def Stock (d : JoinDelete.Physical.Directory) (H : Rows 9) (xs : List Cell)
    (bs : List (Block rep)) := List.Forall₂ (Value d H) xs bs

theorem Value.advance (q : Value d H x l) (more : Extends H J)
    (hit : J.lookup i=some v) (ne : i≠x.addr) (safe : ScratchWrite J i) : Value d (patch J i v w) x l := by
  obtain ⟨present,row,rd,⟨root⟩⟩ := q
  exact ⟨present,row,(Finmap.lookup_insert_of_ne _ (Ne.symm ne)).trans (more _ _ rd),
    ⟨updateRoot (root.move (e:=d) more (fun _ _ => rfl)) hit w safe⟩⟩

theorem Stock.advance (q : Stock d H xs bs) (more : Extends H J)
    (hit : J.lookup i=some v) (ne : i∉xs.map Cell.addr) (safe : ScratchWrite J i) :
    Stock d (patch J i v w) xs bs := by
  induction q with
  | nil => exact .nil
  | cons one _ ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at ne
    exact .cons (one.advance more hit ne.1 safe) (ih ne.2)

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Native
