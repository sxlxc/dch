module

public import DCH.IntervalTree.SymbolicGrowth
public import DCH.IntervalTree.FiniteBoundaries
import Mathlib.Tactic

/-! Endpoint insertion from a live symbolic state, including the new root
and addressed writes of changed node bounds. Specialization of every
finite insertion stream agrees with ordinary real execution. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic
open Perturb Cslib.Algorithms.Lean BTree Filter

inductive Root
  | empty
  | live (h : ℕ) (tree : Tree h)

def Root.real (tag : Point → ℕ) (η : ℝ) : Root → Addressed.Root
  | .empty => .empty
  | .live h t => .live h (realTree tag η h t)

def pair (parent : ℕ) {h} (a b : Tree h) : Tree (h+1) :=
  (parent,⟨2,Page.link (.tip (entry h a)) (.tip (entry h b))⟩)

@[simp] theorem pair_real (tag : Point → ℕ) (η : ℝ) {h} (p : ℕ) (a b : Tree h) :
    realTree tag η (h+1) (pair p a b) = Addressed.pair p (realTree tag η h a) (realTree tag η h b) := by
  simp [pair,Addressed.pair,realTree,Store.real,Page.real]

structure State where
  root : Root
  fresh : ℕ
  extents : ℕ → Site

def State.real (tag : Point → ℕ) (η : ℝ) (s : State) : Addressed.State :=
  ⟨s.root.real tag η,s.fresh⟩

def State.table (tag : Point → ℕ) (η : ℝ) (s : State) : Addressed.Extents :=
  fun i => (s.extents i).real tag η

def publish (m : ℕ → Site) : List Site → ℕ → Site
  | [] => m
  | z::zs => Function.update (publish m zs) z.addr z

theorem publish_real (tag : Point → ℕ) (η : ℝ) (m : ℕ → Site) (cs : List Site) :
    Addressed.publish (fun i => (m i).real tag η) (cs.map (Site.real tag η)) =
      fun i => (publish m cs i).real tag η := by
  induction cs with
  | nil => rfl
  | cons a cs ih =>
    funext i; by_cases eq : i=a.addr
    · subst i; simp [publish,Addressed.publish,Site.real]
    · simp only [List.map_cons,publish,Addressed.publish,show (a.real tag η).addr=a.addr from rfl,Function.update_of_ne eq,ih]

structure Inserted where
  state : State
  events : List Event
  clock : ℕ

def put (exp : Point → ℕ) (g : ℕ) (x : Leaf) (s : State) : TimeM ℕ Inserted :=
  match s.root with
  | .empty =>
    let t : Tree 0 := (s.fresh,x)
    ⟨⟨⟨.live 0 t,s.fresh+1,Function.update s.extents s.fresh (self 0 t)⟩,[],8⟩,8⟩
  | .live h t =>
    let z := growWrites exp g x s.fresh (s.fresh+1) h t
    let b := z.ret.batch
    let (root,records) := match b.result with
      | .one a => (Root.live h a,z.ret.writes)
      | .two a b => let p := pair s.fresh a b; (Root.live (h+1) p,self (h+1) p::z.ret.writes)
    let work := 10+4*records.length
    ⟨⟨⟨root,b.fresh,publish s.extents records⟩,b.events,z.ret.clock+work⟩,z.time+work⟩

def Inserted.real (tag : Point → ℕ) (η : ℝ) (z : Inserted) :
    TimeM ℕ ((Addressed.State × List Addressed.Event) × Addressed.Extents) :=
  ⟨((z.state.real tag η,z.events.map (Event.real tag η)),z.state.table tag η),z.clock⟩

theorem put_real (tag : Point → ℕ) (g : ℕ) (x : Leaf) (s : State) :
    let z := put (powers tag) g x s
    z.time ≤ (budget 3+2)*z.ret.clock ∧
    ∀ᶠ η in PositiveLimit, Addressed.putExtent g (x.value tag η) (s.real tag η) (s.table tag η) = z.ret.real tag η := by
  obtain ⟨rt,f,m⟩ := s
  cases rt with
  | empty =>
    refine ⟨by change 8 ≤ (budget 3+2)*8; omega,Eventually.of_forall fun η => ?_⟩
    have eq : Function.update (fun i => (m i).real tag η) f (Addressed.self 0 (f,x.value tag η)) =
        (fun i => (Function.update m f (self 0 (f,x)) i).real tag η) := by
      funext i; by_cases same : i=f
      · subst i; simp only [Function.update_self]; rfl
      · simp [Function.update_of_ne same]
    exact congrArg (fun table : Addressed.Extents => (⟨(((⟨.live 0 (f,x.value tag η),f+1⟩ : Addressed.State),([] : List Addressed.Event)),table),8⟩ : TimeM ℕ _)) eq
  | live h t =>
    let z := growWrites (powers tag) g x f (f+1) h t
    obtain ⟨price,same⟩ := growWrites_real tag g x f (f+1) h t
    change z.time ≤ (budget 3+2)*z.ret.clock at price
    have extra (n : ℕ) : z.time+(10+4*n) ≤ (budget 3+2)*(z.ret.clock+(10+4*n)) := by
      nlinarith only [price,Nat.zero_le (budget 3*n),Nat.zero_le (budget 3),Nat.zero_le n]
    constructor
    · cases es : z.ret.batch.result with
      | one a => exact (show _ from by simpa only [put,show growWrites (powers tag) g x f (f+1) h t=z from rfl,es] using extra z.ret.writes.length)
      | two a b => exact (show _ from by simpa only [put,show growWrites (powers tag) g x f (f+1) h t=z from rfl,es,List.length_cons] using extra (z.ret.writes.length+1))
    filter_upwards [same] with η eq
    change Addressed.growWrites _ _ _ _ _ _=z.ret.real tag η at eq
    simp only [put,State.real,Root.real,Addressed.putExtent,eq,Log.real,Batch.real,
      show growWrites (powers tag) g x f (f+1) h t=z from rfl]
    cases growResult : z.ret.batch.result with
    | one a =>
      simp [Growth.map,Inserted.real,State.real,Root.real,Nat.add_assoc]
      exact publish_real tag η m _
    | two a b =>
      simp [Growth.map,Inserted.real,State.real,Root.real,←pair_real,←self_real,Nat.add_assoc]
      exact publish_real tag η m (self (h+1) (pair f a b)::z.ret.writes)

structure Stream where
  state : State
  events : List (List Event)
  clock : ℕ

def stream (exp : Point → ℕ) (g : ℕ) (s : State) : List Leaf → TimeM ℕ Stream
  | [] => ⟨⟨s,[],1⟩,1⟩
  | x::xs =>
    let first := put exp g x s
    let tail := stream exp g first.ret.state xs
    ⟨⟨tail.ret.state,first.ret.events::tail.ret.events,first.ret.clock+tail.ret.clock+1⟩,first.time+tail.time+1⟩

def specializedStream (g : ℕ) (s : Addressed.State) (m : Addressed.Extents) : List ℝ →
    TimeM ℕ ((Addressed.State × Addressed.Extents) × List (List Addressed.Event))
  | [] => ⟨((s,m),[]),1⟩
  | x::xs =>
    let first := Addressed.putExtent g x s m
    let tail := specializedStream g first.ret.1.1 first.ret.2 xs
    ⟨(tail.ret.1,first.ret.1.2::tail.ret.2),first.time+tail.time+1⟩

theorem stream_real (tag : Point → ℕ) (g : ℕ) (s : State) (xs : List Leaf) :
    let z := stream (powers tag) g s xs
    z.time ≤ (budget 3+2)*z.ret.clock ∧
    ∀ᶠ η in PositiveLimit, specializedStream g (s.real tag η) (s.table tag η) (xs.map (fun x => x.value tag η)) =
      ⟨((z.ret.state.real tag η,z.ret.state.table tag η),z.ret.events.map (List.map (Event.real tag η))),z.ret.clock⟩ := by
  induction xs generalizing s with
  | nil => exact ⟨by change 1 ≤ (budget 3+2)*1; omega,Eventually.of_forall fun _ => rfl⟩
  | cons x xs ih =>
    let f := put (powers tag) g x s
    let t := stream (powers tag) g f.ret.state xs
    obtain ⟨ft,fs⟩ := put_real tag g x s
    obtain ⟨tt,ts⟩ := ih f.ret.state
    change f.time ≤ _*f.ret.clock at ft
    change t.time ≤ _*t.ret.clock at tt
    change f.time+t.time+1 ≤ _*(f.ret.clock+t.ret.clock+1) ∧ _
    refine ⟨by nlinarith only [ft,tt,Nat.zero_le (budget 3)],?_⟩
    filter_upwards [fs,ts] with η first tail
    simp only [List.map_cons,specializedStream,first,Inserted.real]
    rw [tail]
    rfl

theorem stream_separated (S : Finset Point) (tag : Point → ℕ) (ht : Set.InjOn tag S) (g : ℕ)
    (s : State) (xs : List Leaf) :
    let z := stream (powers tag) g s xs
    ∀ᶠ η in PositiveLimit, PairSeparated (↑(S.image (lift (serialError tag) η)) : Set Point) ∧
      specializedStream g (s.real tag η) (s.table tag η) (xs.map (fun x => x.value tag η)) =
      ⟨((z.ret.state.real tag η,z.ret.state.table tag η),z.ret.events.map (List.map (Event.real tag η))),z.ret.clock⟩ :=
  (lifted_pair_separation S tag ht).and (stream_real tag g s xs).2

end DCH.IntervalTree.Sentinels.Symbolic
