module

public import DCH.IntervalTree.SymbolicBucket
public import DCH.IntervalTree.ExternalErase
import Mathlib.Tactic

/-! Symbolic chunk location and per-line repair, coupled to the same
resident secondary operations and physical deletion/cleanup calls. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic
open Perturb Cslib.Algorithms.Lean BTree Parametric Filter
open scoped Classical
variable {H : Type} {D : ℕ → ℕ}

def walk {α β : Type*} (step : α → β → Run α) (s : α) : List β → Run α
  | [] => ⟨⟨s,1⟩,1⟩
  | x::xs =>
    let a := step s x
    let b := walk step a.ret.data xs
    ⟨⟨b.ret.data,a.ret.clock+b.ret.clock+1⟩,a.time+b.time+1⟩

def realWalk {α β : Type*} (step : α → β → TimeM ℕ α) (s : α) : List β → TimeM ℕ α
  | [] => ⟨s,1⟩
  | x::xs => let a := step s x; let b := realWalk step a.ret xs; ⟨b.ret,a.time+b.time+1⟩

theorem walk_real {α β γ δ : Type*} (f : ℝ→α→γ) (g : ℝ→β→δ) (step : α→β→Run α)
    (one : ℝ→γ→δ→TimeM ℕ γ) (s : α) (xs : List β)
    (ok : ∀ a x, x ∈ xs → priced (step a x) ∧ ∀ᶠ η in PositiveLimit,
      one η (f η a) (g η x)=(step a x).ret.specialize (f η)) :
    priced (walk step s xs) ∧ ∀ᶠ η in PositiveLimit,
      realWalk (one η) (f η s) (xs.map (g η))=(walk step s xs).ret.specialize (f η) := by
  induction xs generalizing s with
  | nil => exact ⟨unit_price _,Eventually.of_forall fun _ => rfl⟩
  | cons x xs ih =>
    let a := step s x
    obtain ⟨atime,asp⟩ := ok s x List.mem_cons_self
    obtain ⟨btime,bsp⟩ := ih a.ret.data (fun a z hz => ok a z (List.mem_cons_of_mem _ hz))
    refine ⟨add_price atime btime (unit_price 1),?_⟩
    filter_upwards [asp,bsp] with η p q
    simp only [List.map_cons,realWalk,p,Measured.specialize]
    change realWalk _ (f η a.ret.data) _ = _ at q
    change (⟨(realWalk _ (f η a.ret.data) _).ret,a.ret.clock+(realWalk _ (f η a.ret.data) _).time+1⟩ : TimeM ℕ _) = _
    rw [q]; rfl

@[simp] theorem zero_value (tag : Point→ℕ) (η : ℝ) : Leaf.zero.value tag η=0 := by
  simp [Leaf.value,Leaf.atom,Atom.value,Sentinels.finite]

def empty (hp : VerticalHeap H D) : Mutable H :=
  ⟨⟨.empty,0,fun i => ⟨i,0,.zero,.zero⟩⟩,BucketMemory.empty hp,fun _ => (.zero,.zero)⟩

theorem empty_real (hp : VerticalHeap H D) (tag : Point→ℕ) (η : ℝ) :
    (empty hp).real tag η = Maintenance.start hp := by
  simp [empty,Maintenance.start,Mutable.real,State.real,Root.real,Addressed.empty]
  constructor
  · congr 1; funext i; simp [realBounds]
  · funext i; simp [State.table,Site.real]

def insertKey (hp : VerticalHeap H D) (point : ℕ→Point) (exp : Point→ℕ) (g : ℕ) (s : Mutable H) (x : Leaf) : Run (Mutable H) :=
  let tree := put exp g x s.tree
  let db := splits hp point exp s.bounds s.db tree.ret.events
  ⟨⟨⟨tree.ret.state,db.ret.data,s.bounds⟩,tree.ret.clock+db.ret.clock+1⟩,tree.time+db.time+1⟩

theorem insertKey_real (hp : VerticalHeap H D) (point : ℕ→Point) (tag : Point→ℕ) (g : ℕ) (s : Mutable H) (x : Leaf) :
    let z := insertKey hp point (powers tag) g s x
    priced z ∧ ∀ᶠ η in PositiveLimit, Maintenance.insertKey hp g point (s.real tag η) (x.value tag η) =
      z.ret.specialize (Mutable.real tag η) := by
  let t := put (powers tag) g x s.tree
  obtain ⟨tt,ts⟩ := put_real tag g x s.tree
  obtain ⟨ct,cs⟩ := splits_real hp point tag s.bounds s.db t.ret.events
  have factor : budget 3+2≤multiplier := by unfold multiplier; omega
  refine ⟨add_price (tt.trans (Nat.mul_le_mul_right _ factor)) ct (unit_price _),?_⟩
  filter_upwards [ts,cs] with η et ec
  simp only [Maintenance.insertKey,Mutable.real,et,Inserted.real]
  change (BucketMemory.splits hp point _ _ _)=_ at ec
  change (⟨⟨⟨t.ret.state.real tag η,(BucketMemory.splits hp point _ s.db (t.ret.events.map _)).ret,_⟩,_⟩,
    t.ret.clock+(BucketMemory.splits hp point _ s.db (t.ret.events.map _)).time+1⟩ : TimeM ℕ (Maintenance.Mutable H)) = _
  rw [ec]; rfl

def keys (hp : VerticalHeap H D) (point : ℕ→Point) (exp : Point→ℕ) (g : ℕ) := walk (insertKey hp point exp g)

theorem keys_real (hp : VerticalHeap H D) (point : ℕ→Point) (tag : Point→ℕ) (g : ℕ) (s : Mutable H) (xs : List Leaf) :
    let z := keys hp point (powers tag) g s xs
    priced z ∧ ∀ᶠ η in PositiveLimit, Maintenance.keys hp g point (s.real tag η) (xs.map (fun x => x.value tag η)) =
      z.ret.specialize (Mutable.real tag η) := by
  have eq (m : Maintenance.Mutable H) (ls : List ℝ) :
      Maintenance.keys hp g point m ls = realWalk (Maintenance.insertKey hp g point) m ls := by
    induction ls generalizing m with | nil => rfl | cons x xs ih => simp [Maintenance.keys,realWalk,ih]
  simpa only [eq,keys] using walk_real (fun η => Mutable.real tag η) (fun η x => x.value tag η)
    (insertKey hp point (powers tag) g) (fun _ => Maintenance.insertKey hp g point) s xs
    (fun a x _ => insertKey_real hp point tag g a x)

def location (exp : Point→ℕ) (s : Mutable H) (a b : Leaf) : Run (Option ℕ) :=
  match s.tree.root with
  | .empty => ⟨⟨none,1⟩,1⟩
  | .live h t => let z := locate exp a b h t; ⟨⟨some z.ret.1.addr,z.ret.2+1⟩,z.time+1⟩

theorem location_real (tag : Point→ℕ) (s : Mutable H) (a b : Leaf) :
    let z := location (powers tag) s a b
    priced z ∧ ∀ᶠ η in PositiveLimit, Maintenance.location (s.real tag η) (a.value tag η) (b.value tag η) =
      z.ret.specialize id := by
  obtain ⟨⟨rt,n,m⟩,db,bounds⟩ := s; cases rt with
  | empty => exact ⟨unit_price _,Eventually.of_forall fun _ => rfl⟩
  | live h t =>
    obtain ⟨cost,same⟩ := locate_real tag a b h t
    have f : budget 3+2≤multiplier := by unfold multiplier; omega
    have k := cost.trans (Nat.mul_le_mul_right _ f)
    refine ⟨by change _+1 ≤ multiplier*(_+1); rw [Nat.mul_add,Nat.mul_one]; have := multiplier_pos; omega,?_⟩
    filter_upwards [same] with η eq
    simp [Maintenance.location,Mutable.real,State.real,Root.real,eq,location,Measured.specialize,Site.real]

structure Placement where
  node : ℕ
  lo : Leaf
  hi : Leaf

def Placement.real (tag : Point→ℕ) (η : ℝ) (p : Placement) : BucketMemory.Placement := ⟨p.node,p.lo.raw tag η,p.hi.raw tag η⟩

def adjust (hp : VerticalHeap H D) (point : ℕ→Point) (exp : Point→ℕ) (tree : State) (s : BucketMemory.State H) (i : ℕ) :
    Option Placement → Run (BucketMemory.State H)
  | none => ⟨⟨s,1⟩,1⟩
  | some z => match s.links.actual.owner i with
    | none => let p := BucketMemory.place hp point s i (some z.node); ⟨⟨p.ret,p.time+2⟩,p.time+2⟩
    | some u =>
      let fits := (tree.extents u).fits exp z.lo z.hi
      if fits.ret then ⟨⟨s,5⟩,fits.time+5⟩
      else
        let rm := BucketMemory.erase hp point s i
        let p := BucketMemory.place hp point rm.ret i (some z.node)
        ⟨⟨p.ret,rm.time+p.time+5⟩,rm.time+p.time+fits.time+5⟩

theorem adjust_real (hp : VerticalHeap H D) (point : ℕ→Point) (tag : Point→ℕ) (tree : State)
    (s : BucketMemory.State H) (i : ℕ) (d : Option Placement) :
    let z := adjust hp point (powers tag) tree s i d
    priced z ∧ ∀ᶠ η in PositiveLimit, BucketMemory.adjust hp point (tree.table tag η) s i (d.map (Placement.real tag η)) =
      z.ret.specialize id := by
  cases d with
  | none => exact ⟨unit_price _,Eventually.of_forall fun _ => rfl⟩
  | some q =>
    cases atU : s.links.actual.owner i with
    | none => simp only [adjust,atU,Option.map_some,BucketMemory.adjust]; exact ⟨unit_price _,Eventually.of_forall fun _ => rfl⟩
    | some u =>
      let f := (tree.extents u).fits (powers tag) q.lo q.hi
      obtain ⟨cap,spec⟩ := Site.fits_real tag (tree.extents u) q.lo q.hi
      change f.time≤2*budget 3+2 at cap
      have maxCost : f.time+5 ≤ multiplier*5 := by unfold multiplier; omega
      constructor
      · simp only [adjust,atU,priced,show Site.fits (powers tag) (tree.extents u) q.lo q.hi=f from rfl]
        split
        · exact maxCost
        · dsimp only
          rw [Nat.mul_add]
          have a := unit_price ((BucketMemory.erase hp point s i).time + (BucketMemory.place hp point
            (BucketMemory.erase hp point s i).ret i (some q.node)).time)
          omega
      filter_upwards [spec] with η fits
      have test : f.ret=true ↔ Sentinels.fits (tree.table tag η u) (q.lo.raw tag η) (q.hi.raw tag η) := by
        rw [show f.ret=_ from fits,decide_eq_true_eq]; rfl
      simp only [adjust,atU,Option.map_some,BucketMemory.adjust,Placement.real,←test,
        show Site.fits (powers tag) (tree.extents u) q.lo q.hi=f from rfl]
      split <;> rfl

structure Target where
  chunk : Leaf × Leaf
  placement : Placement

def Target.real (tag : Point→ℕ) (η : ℝ) (d : Target) : Maintenance.Target :=
  ⟨(d.chunk.1.value tag η,d.chunk.2.value tag η),d.placement.real tag η⟩

def write (hp : VerticalHeap H D) (point : ℕ→Point) (exp : Point→ℕ) (s : Mutable H) (i : ℕ) (d : Option Target) : Run (Mutable H) :=
  let a := adjust hp point exp s.tree s.db i (d.map Target.placement)
  let home := BucketMemory.editHome a.ret.data i ((d.map Target.placement).map Placement.node)
  let tidy := BucketMemory.tidy hp point home.ret (s.db.links.actual.owner i)
  let n := 2+tidy.time+2+2
  ⟨⟨{s with db := tidy.ret,bounds := fun j => if j=i then d.elim (.zero,.zero) Target.chunk else s.bounds j},
    a.ret.clock+home.time+n⟩,a.time+home.time+n⟩

theorem write_real (hp : VerticalHeap H D) (point : ℕ→Point) (tag : Point→ℕ)
    (s : Mutable H) (i : ℕ) (d : Option Target) :
    let z := write hp point (powers tag) s i d
    priced z ∧ ∀ᶠ η in PositiveLimit, Maintenance.write hp point (s.real tag η) i (d.map (Target.real tag η)) =
      z.ret.specialize (Mutable.real tag η) := by
  obtain ⟨tm,spec⟩ := adjust_real hp point tag s.tree s.db i (d.map Target.placement)
  refine ⟨add_price tm (unit_price _) (unit_price _),?_⟩
  filter_upwards [spec] with η eq
  have same : (d.map (Target.real tag η)).map Maintenance.Target.placement=(d.map Target.placement).map (Placement.real tag η) := by cases d <;> rfl
  have at_ : ((d.map Target.placement).map (Placement.real tag η)).map BucketMemory.Placement.node=(d.map Target.placement).map Placement.node := by cases d <;> rfl
  have bounds : (fun j => if j=i then (d.map (Target.real tag η)).elim (0,0) Maintenance.Target.chunk else realBounds tag η s.bounds j) =
    realBounds tag η (fun j => if j=i then d.elim (.zero,.zero) Target.chunk else s.bounds j) := by
    funext j; by_cases h : j=i
    · subst j; cases d <;> simp [realBounds,Target.real]
    · simp [h,realBounds]
  simp only [Maintenance.write,Mutable.real,BucketMemory.changeLine,BucketMemory.revise,same,eq,Measured.specialize,id_eq,at_,bounds]
  simp [write,Nat.add_assoc]

end DCH.IntervalTree.Sentinels.Symbolic
