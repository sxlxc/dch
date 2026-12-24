module

public import DCH.Parametric.RecordExtent
import Mathlib.Tactic

/-! Mutable bucket relocation, extent tests and back-pointer updates on tagged records. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.RecordKeys
open Parametric Cslib.Algorithms.Lean BTree
open scoped Classical

variable {H : Type} {D : ℕ→ℕ}
abbrev Bounds := ℕ→Key×Key
def names (tag : Point→ℕ) (b : Symbolic.Bounds) : Bounds := fun i => (Key.named tag (b i).1,Key.named tag (b i).2)
def setHomes (b : Bounds) (e : Event) (s : Registry.State) : List ℕ → Run Registry.State
  | [] => ⟨⟨s,1⟩,1⟩
  | i::xs =>
    let loc := e.dest (b i).1 (b i).2
    let first := Registry.edit .canonical s i (some loc.ret)
    let tail := setHomes b e first.ret xs
    ⟨⟨tail.ret.data,first.time+tail.ret.clock+2⟩,first.time+tail.time+loc.time+2⟩

def splitHomes (b : Bounds) (e : Event) (s : Registry.State) : Run Registry.State :=
  let ls := Incidence.enumerate s.canonical e.old
  let out := setHomes b e s ls.ret
  let rest := 2*ls.ret.length+2
  ⟨⟨out.ret.data,ls.time+out.ret.clock+rest⟩,ls.time+out.time+rest⟩

def split (hp : VerticalHeap H D) (point : ℕ→Point) (bounds : Bounds)
    (s : BucketMemory.State H) (e : Event) : Run (BucketMemory.State H) :=
  let links := splitHomes bounds e s.links
  let next := BucketMemory.clean hp point {s with links := links.ret.data} e.old
  ⟨⟨next.ret,links.ret.clock+next.time+1⟩,links.time+next.time+1⟩

def splits (hp : VerticalHeap H D) (point : ℕ→Point) (bounds : Bounds)
    (s : BucketMemory.State H) : List Event → Run (BucketMemory.State H)
  | [] => ⟨⟨s,1⟩,1⟩
  | e::es =>
    let down := splits hp point bounds s es
    let up := split hp point bounds down.ret.data e
    ⟨⟨up.ret.data,down.ret.clock+up.ret.clock+1⟩,down.time+up.time+1⟩


theorem homes_named (tag : Point→ℕ) (b : Symbolic.Bounds) (e : Symbolic.Event) (s : Registry.State) (xs : List ℕ) :
    setHomes (names tag b) (Event.named tag e) s xs=Symbolic.setHomes (powers tag) b e s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons i xs ih => simp only [setHomes,Symbolic.setHomes,names,Event.dest_named,ih]
theorem splitHomes_named (tag : Point→ℕ) (b : Symbolic.Bounds) (e : Symbolic.Event) (s : Registry.State) :
    splitHomes (names tag b) (Event.named tag e) s=Symbolic.splitHomes (powers tag) b e s := by
  simp only [splitHomes,Symbolic.splitHomes,show (Event.named tag e).old=e.old from rfl,homes_named]
theorem split_named (tag : Point→ℕ) (hp : VerticalHeap H D) (point : ℕ→Point) (b : Symbolic.Bounds) (s : BucketMemory.State H) (e : Symbolic.Event) :
    split hp point (names tag b) s (Event.named tag e)=Symbolic.split hp point (powers tag) b s e := by
  simp only [split,Symbolic.split,splitHomes_named,show (Event.named tag e).old=e.old from rfl]
theorem splits_named (tag : Point→ℕ) (hp : VerticalHeap H D) (point : ℕ→Point) (b : Symbolic.Bounds) (s : BucketMemory.State H) (es : List Symbolic.Event) :
    splits hp point (names tag b) s (es.map (Event.named tag))=Symbolic.splits hp point (powers tag) b s es := by
  induction es with | nil => rfl | cons e es ih => simp only [List.map_cons,splits,Symbolic.splits,ih,split_named]
structure Mutable (H : Type) where
  tree : State
  db : BucketMemory.State H
  bounds : Bounds

def empty (hp : VerticalHeap H D) : Mutable H :=
  ⟨⟨.empty,0,fun i => ⟨i,0,.zero,.zero⟩⟩,BucketMemory.empty hp,fun _ => (.zero,.zero)⟩

def insertKey (hp : VerticalHeap H D) (point : ℕ→Point) (g : ℕ) (s : Mutable H) (x : Key) : Run (Mutable H) :=
  let tree := put g x s.tree
  let db := splits hp point s.bounds s.db tree.ret.events
  ⟨⟨⟨tree.ret.state,db.ret.data,s.bounds⟩,tree.ret.clock+db.ret.clock+1⟩,tree.time+db.time+1⟩

def keys (hp : VerticalHeap H D) (point : ℕ→Point) (g : ℕ) := walk (insertKey hp point g)

def location (s : Mutable H) (a b : Key) : Run (Option ℕ) :=
  match s.tree.root with
  | .empty => ⟨⟨none,1⟩,1⟩
  | .live h t => let z := locate a b h t; ⟨⟨some z.ret.1.addr,z.ret.2+1⟩,z.time+1⟩

structure Placement where
  node : ℕ
  lo : Key
  hi : Key

def adjust (hp : VerticalHeap H D) (point : ℕ→Point) (tree : State) (s : BucketMemory.State H) (i : ℕ) :
    Option Placement → Run (BucketMemory.State H)
  | none => ⟨⟨s,1⟩,1⟩
  | some z => match s.links.actual.owner i with
    | none => let p := BucketMemory.place hp point s i (some z.node); ⟨⟨p.ret,p.time+2⟩,p.time+2⟩
    | some u =>
      let fits := (tree.extents u).fits z.lo z.hi
      if fits.ret then ⟨⟨s,5⟩,fits.time+5⟩
      else
        let rm := BucketMemory.erase hp point s i
        let p := BucketMemory.place hp point rm.ret i (some z.node)
        ⟨⟨p.ret,rm.time+p.time+5⟩,rm.time+p.time+fits.time+5⟩

structure Target where
  chunk : Key × Key
  placement : Placement

def write (hp : VerticalHeap H D) (point : ℕ→Point) (s : Mutable H) (i : ℕ) (d : Option Target) : Run (Mutable H) :=
  let a := adjust hp point s.tree s.db i (d.map Target.placement)
  let home := BucketMemory.editHome a.ret.data i ((d.map Target.placement).map Placement.node)
  let tidy := BucketMemory.tidy hp point home.ret (s.db.links.actual.owner i)
  let n := 2+tidy.time+2+2
  ⟨⟨{s with db := tidy.ret,bounds := fun j => if j=i then d.elim (.zero,.zero) Target.chunk else s.bounds j},
    a.ret.clock+home.time+n⟩,a.time+home.time+n⟩


def Mutable.named (tag : Point→ℕ) (s : Symbolic.Mutable H) : Mutable H :=
  ⟨State.named tag s.tree,s.db,names tag s.bounds⟩
def Placement.named (tag : Point→ℕ) (d : Symbolic.Placement) : Placement :=
  ⟨d.node,Key.named tag d.lo,Key.named tag d.hi⟩
def Target.named (tag : Point→ℕ) (d : Symbolic.Target) : Target :=
  ⟨(Key.named tag d.chunk.1,Key.named tag d.chunk.2),Placement.named tag d.placement⟩
def liftRun {α β : Type*} (f : α→β) (z : Run α) : Run β := ⟨⟨f z.ret.data,z.ret.clock⟩,z.time⟩

theorem insert_named (tag : Point→ℕ) (hp : VerticalHeap H D) (point : ℕ→Point) (g : ℕ)
    (s : Symbolic.Mutable H) (x : Leaf) :
    insertKey hp point g (Mutable.named tag s) (Key.named tag x)=liftRun (Mutable.named tag) (Symbolic.insertKey hp point (powers tag) g s x) := by
  simp only [insertKey,Symbolic.insertKey,Mutable.named,put_named,Inserted.named,splits_named,liftRun]

theorem walk_named {α β γ δ : Type*} (f : α→β) (g : γ→δ) (read : β→δ→Run β) (raw : α→γ→Run α)
    (ok : ∀ a b,read (f a) (g b)=liftRun f (raw a b)) (s : α) (xs : List γ) :
    walk read (f s) (xs.map g)=liftRun f (walk raw s xs) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,walk,ok,liftRun,ih]

theorem keys_named (tag : Point→ℕ) (hp : VerticalHeap H D) (point : ℕ→Point) (g : ℕ) (s : Symbolic.Mutable H) (xs : List Leaf) :
    keys hp point g (Mutable.named tag s) (xs.map (Key.named tag))=liftRun (Mutable.named tag) (Symbolic.keys hp point (powers tag) g s xs) :=
  walk_named _ _ _ _ (insert_named tag hp point g) _ _

theorem location_named (tag : Point→ℕ) (s : Symbolic.Mutable H) (a b : Leaf) :
    location (Mutable.named tag s) (Key.named tag a) (Key.named tag b)=Symbolic.location (powers tag) s a b := by
  cases eq : s.tree.root with
  | empty => simp [location,Symbolic.location,Mutable.named,State.named,eq,Root.named]
  | live h t => simp [location,Symbolic.location,Mutable.named,State.named,eq,Root.named,locate_named,Site.named]

theorem adjust_named (tag : Point→ℕ) (hp : VerticalHeap H D) (point : ℕ→Point) (tree : Symbolic.State) (s : BucketMemory.State H)
    (i : ℕ) (d : Option Symbolic.Placement) :
    adjust hp point (State.named tag tree) s i (d.map (Placement.named tag))=Symbolic.adjust hp point (powers tag) tree s i d := by
  cases d with
  | none => rfl
  | some d =>
    simp only [Option.map_some,adjust,Symbolic.adjust,State.named,Placement.named,Site.fits_named]
    cases s.links.actual.owner i <;> rfl

theorem write_named (tag : Point→ℕ) (hp : VerticalHeap H D) (point : ℕ→Point) (s : Symbolic.Mutable H)
    (i : ℕ) (d : Option Symbolic.Target) :
    write hp point (Mutable.named tag s) i (d.map (Target.named tag))=
      liftRun (Mutable.named tag) (Symbolic.write hp point (powers tag) s i d) := by
  have pl : (d.map (Target.named tag)).map Target.placement=(d.map Symbolic.Target.placement).map (Placement.named tag) := by cases d <;> rfl
  have nd : ((d.map (Target.named tag)).map Target.placement).map Placement.node=(d.map Symbolic.Target.placement).map Symbolic.Placement.node := by cases d <;> rfl
  rw [pl] at nd
  simp only [write,Symbolic.write,Mutable.named,pl,nd,adjust_named,liftRun]
  congr 3
  funext k
  by_cases same : k=i
  · subst k;cases d <;> simp [names,Key.named,Target.named]
  · simp [names,same]

end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys
