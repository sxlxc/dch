module
public import DCH.Unified.Merger.SpineFront.FlipRun
public import DCH.Unified.Merger.SpineFront.GuardedSplice
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open Extract CutList

def slabFlipAndPin := Routine.seq (main 19) (spineSlabRoutine.bank R_win) flipAndPin
def guardedEditRoutine (flip : Bool) := if flip then slabFlipAndPin else slabSpliceAndPin
def guardTime (flip : Bool) (xs : List Point) :=
  if flip then C_slab + 1 + flipWork else guardWork xs
def guardCost := C_slab + 400 + 3 * predClock polyOrient

def guardChange (x : Data) (a : Anchors) (lo hi : Loc) (flip : Bool)
    (xs : List Point) (before ext : Heap) (root : ℕ) (vs : List Loc) :=
  if flip then
    ∃ l c n g, FlipCells a before l c n ∧ vs = [single x a lo hi] ∧
      DroppedCut root x a.pivot.side (obsolete x a.pivot.side a lo hi true xs)
        (lowered before x a lo hi l c n) g ∧
      ext = Passage.complete g lo a.pivot hi vs
  else
    ∃ patch g idx e m, DroppedCut root x (a.pivot.side) (obsolete x a.pivot.side a lo hi false xs) before g ∧
      patch.Disjoint g ∧ PivotCells a idx g ∧
      ext = Passage.complete (spliced patch a idx g lo hi e) lo a.pivot hi vs ∧
      patch.Disjoint before ∧ PacketReady x a lo hi xs patch vs m ∧
      Ends (mainBank (aux m)) patch (vs.map Loc.addr) (vs.map Loc.node) e

structure GuardedEdit (root : ℕ) (I J : Inputs) (K G : Finset Point) (u u' : Name)
    (b flip : Bool) (p : Point) (xs : List Point) (h f : Heap) (s t : Full)
    (owned ext : Heap) (x data : Data) (a : Anchors) (lo hi : Loc)
    (rows : List (Bool × SiteData)) (l r : List ℕ) (vs : List Loc) : Prop where
  slab : ∃ mid before,
    PostSlab root I J K G u b flip p xs h f (low mid) owned before x a lo hi rows l r ∧
    guardChange x a lo hi flip xs before ext root vs
  split : Split t.heap owned (ext ∪ f)
  disjoint : ext.Disjoint f
  pins : SurvivingCutPins data ext
  model : Forecast x data I J K G b flip a lo hi xs vs
  names : LaneNames I J G b flip p xs u u' x a lo hi ext
  saved : Saved (low (core t)) h root l (ids rows) r
  head : (core t).reg 1 = front (ids rows)
  candidates : Candidates (bank (core t)) x lo a.pivot hi (s.reg (main 1))
  queue : WindowQueue.Rows t.heap (rows.map Prod.snd)
  closed : ∀ z ∈ rows.map Prod.snd, ClosedSite x t.heap z
  size : t.size + (if flip then 0 else 4) + 3 * (obsolete x b a lo hi flip xs).card =
    s.size + (if flip then 0 else 4*xs.length)
  reserve : guardTime flip xs + archiveReserve (remainder x (rows.map Prod.snd)) +
    archiveReserve (rows.map Prod.snd) = x.reserve + guardTime flip xs
  expiry : ∀ᶠ τ in levels, obsolete x b a lo hi flip xs =
    expired x τ b ((painted τ J G).side b).toFinset

  report : (core t).reg 119 = .scalar (if packetAlive x b a flip xs then 1 else 0)
  packetBases : flip = false → ∀ D, Supplied D f (s.reg (main 1)) false xs → PacketBases D vs

theorem guard_bound (flip : Bool) (xs : List Point) :
    guardTime flip xs ≤ guardCost * (1 + xs.length) := by
  unfold guardTime guardCost guardWork packetWork packWork flipWork
  cases flip <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;> nlinarith

end DCH.Unified.Merger.SpineFront
