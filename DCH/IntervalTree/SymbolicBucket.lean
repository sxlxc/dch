module

public import DCH.IntervalTree.SymbolicLocate
public import DCH.IntervalTree.ReportTransaction
import Mathlib.Tactic

/-! The B-tree's symbolic split events drive the actual intrusive lists
and resident heap cleanup. Only comparisons between tagged boundaries
differ from their real counterparts. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic
open Perturb Cslib.Algorithms.Lean BTree Parametric Filter
open scoped Classical

def multiplier := 2*budget 3+5

theorem multiplier_pos : 1 ≤ multiplier := by unfold multiplier; omega

structure Measured (α : Type*) where
  data : α
  clock : ℕ

def Measured.specialize {α β} (v : α → β) (z : Measured α) : TimeM ℕ β := ⟨v z.data,z.clock⟩

abbrev Run (α : Type*) := TimeM ℕ (Measured α)

def priced {α : Type*} (r : Run α) := r.time ≤ multiplier*r.ret.clock

theorem add_price {a b work m n clock : ℕ} (ha : a≤multiplier*m) (hb : b≤multiplier*n)
    (hc : work≤multiplier*clock) : a+b+work≤multiplier*(m+n+clock) := by
  rw [Nat.mul_add,Nat.mul_add]; omega

theorem unit_price (n : ℕ) : n ≤ multiplier*n := Nat.le_mul_of_pos_left _ multiplier_pos

abbrev Bounds := ℕ → Leaf × Leaf

def realBounds (tag : Point → ℕ) (η : ℝ) (b : Bounds) : BucketMemory.Bounds :=
  fun i => ((b i).1.value tag η,(b i).2.value tag η)

def setHomes (exp : Point → ℕ) (b : Bounds) (e : Event) (s : Registry.State) : List ℕ → Run Registry.State
  | [] => ⟨⟨s,1⟩,1⟩
  | i::xs =>
    let loc := e.dest exp (b i).1 (b i).2
    let first := Registry.edit .canonical s i (some loc.ret)
    let tail := setHomes exp b e first.ret xs
    ⟨⟨tail.ret.data,first.time+tail.ret.clock+2⟩,first.time+tail.time+loc.time+2⟩

theorem setHomes_real (tag : Point → ℕ) (b : Bounds) (e : Event) (s : Registry.State) (xs : List ℕ) :
    let z := setHomes (powers tag) b e s xs
    priced z ∧ ∀ᶠ η in PositiveLimit,
      Registry.setHomes s (fun i => some ((e.real tag η).dest ((b i).1.value tag η) ((b i).2.value tag η))) xs =
      z.ret.specialize id := by
  induction xs generalizing s with
  | nil => exact ⟨unit_price _,Eventually.of_forall fun _ => rfl⟩
  | cons i xs ih =>
    let loc := e.dest (powers tag) (b i).1 (b i).2
    let first := Registry.edit .canonical s i (some loc.ret)
    let tail := setHomes (powers tag) b e first.ret xs
    obtain ⟨ltm,lsp⟩ := e.dest_real tag (b i).1 (b i).2
    obtain ⟨tt,ts⟩ := ih first.ret
    change tail.time≤multiplier*tail.ret.clock at tt
    change loc.time≤2*(budget 3+2)+1 at ltm
    constructor
    · change first.time+tail.time+loc.time+2 ≤ multiplier*(first.time+tail.ret.clock+2)
      have large := unit_price first.time
      have rest : loc.time+2≤multiplier*2 := by unfold multiplier; omega
      rw [Nat.mul_add,Nat.mul_add]; omega
    filter_upwards [lsp,ts] with η selected same
    change (e.real tag η).dest _ _=loc.ret at selected
    simp only [Registry.setHomes,selected]
    change _ = tail.ret.specialize id at same
    change (⟨(Registry.setHomes first.ret _ xs).ret,first.time+(Registry.setHomes first.ret _ xs).time+2⟩ : TimeM ℕ _) = _
    rw [same]; rfl

def splitHomes (exp : Point→ℕ) (b : Bounds) (e : Event) (s : Registry.State) : Run Registry.State :=
  let ls := Incidence.enumerate s.canonical e.old
  let out := setHomes exp b e s ls.ret
  let rest := 2*ls.ret.length+2
  ⟨⟨out.ret.data,ls.time+out.ret.clock+rest⟩,ls.time+out.time+rest⟩

theorem splitHomes_real (tag : Point → ℕ) (b : Bounds) (e : Event) (s : Registry.State) :
    let z := splitHomes (powers tag) b e s
    priced z ∧ ∀ᶠ η in PositiveLimit, Registry.splitHomes s (e.real tag η) (realBounds tag η b) =
      z.ret.specialize id := by
  let ls := Incidence.enumerate s.canonical e.old
  let z := setHomes (powers tag) b e s ls.ret
  obtain ⟨t,sp⟩ := setHomes_real tag b e s ls.ret
  refine ⟨add_price (unit_price _) t (unit_price _),?_⟩
  filter_upwards [sp] with η h
  exact congrArg (fun out : TimeM ℕ Registry.State => (⟨out.ret,ls.time+out.time+2*ls.ret.length+2⟩ : TimeM ℕ _)) h |>.trans (by simp [splitHomes,Measured.specialize,ls,Nat.add_assoc])

variable {H : Type} {D : ℕ→ℕ}

def split (hp : VerticalHeap H D) (point : ℕ→Point) (exp : Point→ℕ) (bounds : Bounds)
    (s : BucketMemory.State H) (e : Event) : Run (BucketMemory.State H) :=
  let links := splitHomes exp bounds e s.links
  let next := BucketMemory.clean hp point {s with links := links.ret.data} e.old
  ⟨⟨next.ret,links.ret.clock+next.time+1⟩,links.time+next.time+1⟩

theorem split_real (hp : VerticalHeap H D) (point : ℕ→Point) (tag : Point→ℕ) (bounds : Bounds)
    (s : BucketMemory.State H) (e : Event) :
    let z := split hp point (powers tag) bounds s e
    priced z ∧ ∀ᶠ η in PositiveLimit, BucketMemory.split hp point (realBounds tag η bounds) s (e.real tag η) =
      z.ret.specialize id := by
  obtain ⟨time,same⟩ := splitHomes_real tag bounds e s.links
  refine ⟨add_price time (unit_price _) (unit_price 1),?_⟩
  filter_upwards [same] with η eq
  simp only [BucketMemory.split,eq,Measured.specialize,id_eq]
  rfl

def splits (hp : VerticalHeap H D) (point : ℕ→Point) (exp : Point→ℕ) (bounds : Bounds)
    (s : BucketMemory.State H) : List Event → Run (BucketMemory.State H)
  | [] => ⟨⟨s,1⟩,1⟩
  | e::es =>
    let down := splits hp point exp bounds s es
    let up := split hp point exp bounds down.ret.data e
    ⟨⟨up.ret.data,down.ret.clock+up.ret.clock+1⟩,down.time+up.time+1⟩

theorem splits_real (hp : VerticalHeap H D) (point : ℕ→Point) (tag : Point→ℕ) (bounds : Bounds)
    (s : BucketMemory.State H) (es : List Event) :
    let z := splits hp point (powers tag) bounds s es
    priced z ∧ ∀ᶠ η in PositiveLimit, BucketMemory.splits hp point (realBounds tag η bounds) s
      (es.map (Event.real tag η)) = z.ret.specialize id := by
  induction es with
  | nil => exact ⟨unit_price _,Eventually.of_forall fun _ => rfl⟩
  | cons e es ih =>
    let down := splits hp point (powers tag) bounds s es
    obtain ⟨c,sp⟩ := ih
    obtain ⟨cost,same⟩ := split_real hp point tag bounds down.ret.data e
    refine ⟨add_price c cost (unit_price 1),?_⟩
    filter_upwards [sp,same] with η first last
    change BucketMemory.splits _ _ _ _ _ = down.ret.specialize id at first
    simp only [List.map_cons,BucketMemory.splits,first,Measured.specialize,id_eq,last]
    rfl

structure Mutable (H : Type) where
  tree : State
  db : BucketMemory.State H
  bounds : Bounds

def Mutable.real (tag : Point→ℕ) (η : ℝ) (s : Mutable H) : Maintenance.Mutable H :=
  ⟨⟨s.tree.real tag η,s.db,realBounds tag η s.bounds⟩,s.tree.table tag η⟩

end DCH.IntervalTree.Sentinels.Symbolic
