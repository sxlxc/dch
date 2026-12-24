module

public import DCH.Parametric.RecordGrowth
import Mathlib.Tactic

/-! Store tagged roots, extents and split keys throughout insertion and canonical location. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.RecordKeys
open Parametric Cslib.Algorithms.Lean BTree
open scoped Classical

inductive Root
  | empty
  | live (h : ℕ) (tree : Tree h)

def Root.named (tag : Point→ℕ) : Symbolic.Root→Root
  | .empty => .empty | .live h t => .live h (treeNamed tag h t)
def pair (parent : ℕ) {h} (a b : Tree h) : Tree (h+1) :=
  (parent,⟨2,Page.link (.tip (entry h a)) (.tip (entry h b))⟩)

theorem pair_named (tag : Point→ℕ) (parent : ℕ) {h} (a b : Symbolic.Tree h) :
    pair parent (treeNamed tag h a) (treeNamed tag h b)=treeNamed tag (h+1) (Symbolic.pair parent a b) := by
  simp [pair,Symbolic.pair,treeNamed,Store.named,Page.named,Page.link,Symbolic.Page.link,Page.low,Page.high,Symbolic.Page.low,Symbolic.Page.high,Item.named]
structure State where
  root : Root
  fresh : ℕ
  extents : ℕ → Site

def publish (m : ℕ → Site) : List Site → ℕ → Site
  | [] => m
  | z::zs => Function.update (publish m zs) z.addr z

structure Inserted where
  state : State
  events : List Event
  clock : ℕ

def put (g : ℕ) (x : Key) (s : State) : TimeM ℕ Inserted :=
  match s.root with
  | .empty =>
    let t : Tree 0 := (s.fresh,x)
    ⟨⟨⟨.live 0 t,s.fresh+1,Function.update s.extents s.fresh (self 0 t)⟩,[],8⟩,8⟩
  | .live h t =>
    let z := growWrites g x s.fresh (s.fresh+1) h t
    let b := z.ret.batch
    let (root,records) := match b.result with
      | .one a => (Root.live h a,z.ret.writes)
      | .two a b => let p := pair s.fresh a b; (Root.live (h+1) p,self (h+1) p::z.ret.writes)
    let work := 10+4*records.length
    ⟨⟨⟨root,b.fresh,publish s.extents records⟩,b.events,z.ret.clock+work⟩,z.time+work⟩

def State.named (tag : Point→ℕ) (s : Symbolic.State) : State :=
  ⟨Root.named tag s.root,s.fresh,fun i => Site.named tag (s.extents i)⟩
def Inserted.named (tag : Point→ℕ) (z : Symbolic.Inserted) : Inserted :=
  ⟨State.named tag z.state,z.events.map (Event.named tag),z.clock⟩
theorem update_named {α β : Type*} (f : α→β) (m : ℕ→α) (i : ℕ) (x : α) :
    Function.update (fun k => f (m k)) i (f x)=fun k => f (Function.update m i x k) := by
  funext k;by_cases e : k=i <;> simp [e]
theorem publish_named (tag : Point→ℕ) (m : ℕ→Symbolic.Site) (xs : List Symbolic.Site) :
    publish (fun i => Site.named tag (m i)) (xs.map (Site.named tag))=fun i => Site.named tag (Symbolic.publish m xs i) := by
  induction xs with
  | nil => rfl
  | cons q xs ih =>
    simp only [List.map_cons,publish,Symbolic.publish,ih,show (Site.named tag q).addr=q.addr from rfl,update_named]
theorem put_named (tag : Point→ℕ) (g : ℕ) (x : Leaf) (s : Symbolic.State) :
    let q := Symbolic.put (powers tag) g x s
    put g (Key.named tag x) (State.named tag s)=⟨Inserted.named tag q.ret,q.time⟩ := by
  obtain ⟨root,n,m⟩ := s
  cases root with
  | empty =>
    change (⟨⟨⟨_,_,Function.update _ n (Site.named tag (Symbolic.self 0 (n,x)))⟩,_,_⟩,_⟩ : TimeM ℕ Inserted)=_
    simp only [State.named,update_named];rfl
  | live h t =>
    let z := Symbolic.growWrites (powers tag) g x n (n+1) h t
    have run := grow_named tag g x n (n+1) h t
    change growWrites _ _ _ _ _ _=⟨Log.named tag z.ret,z.time⟩ at run
    simp only [put,Symbolic.put,State.named,Root.named,run,Log.named,Batch.named]
    dsimp only [z] at *
    cases e : (Symbolic.growWrites (powers tag) g x n (n+1) h t).ret.batch.result with
    | one t =>
      simp only [Growth.map,List.length_map,publish_named,Inserted.named,State.named,Root.named]
    | two t u =>
      simp only [Growth.map,pair_named,self_named,←List.map_cons,List.length_map,publish_named,Inserted.named,State.named,Root.named]
def side (lo hi l r : Key) : TimeM ℕ (Side × ℕ) :=
  let sep := Cut.separator l r
  let left := test (.key hi) sep
  if left.ret=.lt then ⟨(.left,1),left.time+1⟩
  else
    let right := test sep (.key lo)
    ⟨(if right.ret=.lt then .right else .middle,2),left.time+right.time+2⟩

theorem side_named (tag : Point→ℕ) (lo hi a b : Leaf) :
    side (Key.named tag lo) (Key.named tag hi) (Key.named tag a) (Key.named tag b)=Symbolic.side (powers tag) lo hi a b := by
  simp [side,Symbolic.side,test_ks,test_sk]

def Event.dest (e : Event) (lo hi : Key) : TimeM ℕ ℕ :=
  let z := side lo hi e.leftHigh e.rightLow
  ⟨match z.ret.1 with | .left => e.old | .right => e.sibling | .middle => e.parent,z.time+1⟩

theorem Event.dest_named (tag : Point→ℕ) (e : Symbolic.Event) (lo hi : Leaf) :
    (Event.named tag e).dest (Key.named tag lo) (Key.named tag hi)=e.dest (powers tag) lo hi := by
  simp only [dest,Symbolic.Event.dest,named,side_named];cases (Symbolic.side (powers tag) lo hi e.leftHigh e.rightLow).ret.1 <;> rfl
def Site.fits (s : Site) (lo hi : Key) : TimeM ℕ Bool :=
  let l := test (.key lo) (.key s.lo)
  let r := test (.key s.hi) (.key hi)
  ⟨decide (l.ret≠.lt ∧ r.ret≠.lt),l.time+r.time+2⟩

theorem Site.fits_named (tag : Point→ℕ) (s : Symbolic.Site) (lo hi : Leaf) :
    (Site.named tag s).fits (Key.named tag lo) (Key.named tag hi)=s.fits (powers tag) lo hi := by
  simp [fits,Symbolic.Site.fits,named,test_kk]
namespace Page
variable {α β : Type*}
def shared (lo hi : Key) : Page α → TimeM ℕ (Option (Item α) × ℕ)
  | .tip e => ⟨(some e,1),1⟩
  | .fork _ _ a b l r =>
    let s := side lo hi a b
    let next := match s.ret.1 with | .left => shared lo hi l | .right => shared lo hi r | .middle => ⟨(none,0),0⟩
    ⟨(next.ret.1,next.ret.2+s.ret.2),next.time+s.time⟩

theorem shared_named (tag : Point→ℕ) (f : α→β) (lo hi : Leaf) (p : Symbolic.Page α) :
    let z := Symbolic.Page.shared (powers tag) lo hi p
    shared (Key.named tag lo) (Key.named tag hi) (named tag f p)=⟨(z.ret.1.map (Item.named tag f),z.ret.2),z.time⟩ := by
  induction p with
  | tip => rfl
  | fork _ _ a b l r il ir =>
    simp only [shared,Symbolic.Page.shared,named,side_named]
    cases (Symbolic.side (powers tag) lo hi a b).ret.1 <;> simp only [il,ir,Option.map_none]
end Page
def locate (lo hi : Key) : (h : ℕ) → Tree h → TimeM ℕ (Site × ℕ)
  | 0,t => ⟨(self 0 t,1),1⟩
  | h+1,t =>
    let s := Page.shared lo hi t.2.dir
    let next := match s.ret.1 with
      | none => (⟨(self (h+1) t,0),0⟩ : TimeM ℕ _)
      | some c => locate lo hi h c.data
    ⟨(next.ret.1,s.ret.2+next.ret.2+1),s.time+next.time+1⟩

theorem locate_named (tag : Point→ℕ) (lo hi : Leaf) (h : ℕ) (t : Symbolic.Tree h) :
    let z := Symbolic.locate (powers tag) lo hi h t
    locate (Key.named tag lo) (Key.named tag hi) h (treeNamed tag h t)=⟨(Site.named tag z.ret.1,z.ret.2),z.time⟩ := by
  induction h with
  | zero => rfl
  | succ h ih =>
    let q := Symbolic.Page.shared (powers tag) lo hi t.2.dir
    have step := Page.shared_named tag (treeNamed tag h) lo hi t.2.dir
    change Page.shared _ _ _=⟨(q.ret.1.map _,q.ret.2),q.time⟩ at step
    simp only [locate,Symbolic.locate,treeNamed,Store.named,step]
    cases eq : q.ret.1 with
    | none =>
      simp only [Option.map_none]
      exact congrArg (fun a => (⟨(a,q.ret.2+0+1),q.time+0+1⟩ : TimeM ℕ _)) (self_named tag (h+1) t)
    | some a => simp only [Option.map_some,Item.named,ih];rfl

end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys
