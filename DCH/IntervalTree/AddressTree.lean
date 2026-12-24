module

public import DCH.IntervalTree.DirectoryMap
import Mathlib.Tactic

/-! Stable address fields in the endpoint tree. Overflow retains the old
address in the left sibling and allocates the right sibling. A split
event carries its parent address and the actual dividing coordinate.
The returned event list can be processed from the leaves to the root. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BTree.Addressed
open Cslib.Algorithms.Lean

@[reducible] def Tree : ℕ → Type
  | 0 => ℕ × ℝ
  | h+1 => ℕ × Store (Tree h)

def id : (h : ℕ) → Tree h → ℕ
  | 0,t => t.1
  | _+1,t => t.1

def entry : (h : ℕ) → Tree h → Child (Tree h)
  | 0,t => ⟨t,t.2,t.2⟩
  | _+1,t => ⟨t,t.2.dir.low,t.2.dir.high⟩

def forget : (h : ℕ) → Tree h → Cached.Tree h
  | 0,t => t.2
  | h+1,t => t.2.map (forget h)

theorem forget_entry (h : ℕ) (t : Tree h) : (entry h t).map (forget h) = Cached.entry h (forget h t) := by
  cases h <;> simp [entry,forget,Cached.entry,Store.map,Child.map]

structure Event where
  old : ℕ
  sibling : ℕ
  parent : ℕ
  cut : ℝ
  height : ℕ

/-- A real child split distinguishes three destinations with two endpoint
comparisons when relocating the old canonical list. -/
def Event.dest (e : Event) (lo hi : ℝ) :=
  if hi < e.cut then e.old else if e.cut < lo then e.sibling else e.parent

structure Batch (h : ℕ) where
  result : Growth (Tree h)
  events : List Event
  fresh : ℕ

def attach {h : ℕ} (old parent : ℕ) (b : Batch h) : Growth (Store (Tree h)) → Batch (h+1)
  | .one a => ⟨.one (old,a),b.events,b.fresh⟩
  | .two a r => ⟨.two (old,a) (b.fresh,r),⟨old,b.fresh,parent,(a.dir.high+r.dir.low)/2,h+1⟩::b.events,b.fresh+1⟩

def grow (g : ℕ) (x : ℝ) (parent fresh : ℕ) : (h : ℕ) → Tree h → TimeM ℕ (Batch h)
  | 0,t =>
    if x=t.2 then ⟨⟨.one t,[],fresh⟩,4⟩
    else if x<t.2 then ⟨⟨.two (fresh,x) t,[],fresh+1⟩,5⟩
    else ⟨⟨.two t (fresh,x),[],fresh+1⟩,5⟩
  | h+1,t =>
    let p := t.2
    let site := Directory.seek x p.dir []
    let child := grow g x t.1 fresh h site.ret.entry.data
    let up := p.repair g site.ret (child.ret.result.map (entry h))
    ⟨attach t.1 parent child.ret up.ret,site.time+child.time+up.time+16⟩

theorem grow_sim (g : ℕ) (x : ℝ) (parent fresh : ℕ) (h : ℕ) (t : Tree h) :
    let a := grow g x parent fresh h t
    let b := Cached.logged g x h (forget h t)
    a.ret.result.map (forget h) = b.ret.result ∧
      a.ret.events.map Event.height = b.ret.splits.map Cached.Split.height ∧ a.time = b.time+6*h+2 := by
  induction h generalizing parent fresh with
  | zero =>
    by_cases e : x=t.2 <;> by_cases b : x<t.2 <;> simp [grow,Cached.logged,Cached.grow,forget,e,b,Growth.map]
  | succ h ih =>
    let c := (Directory.seek x t.2.dir []).ret
    let z := grow g x t.1 fresh h c.entry.data
    let p := t.2.repair g c (z.ret.result.map (entry h))
    let f := forget h
    have ⟨sub,events,time⟩ := ih t.1 fresh c.entry.data
    have site := Directory.map_seek f x t.2.dir []
    simp only [List.map_nil] at site
    have m : (z.ret.result.map (entry h)).map (Child.map f) = (z.ret.result.map f).map (Cached.entry h) := by
      cases z.ret.result <;> simp [Growth.map,f,forget_entry]
    have fix := Store.map_repair f g t.2 c (z.ret.result.map (entry h))
    rw [m,show z.ret.result.map f = _ from sub] at fix
    change (t.2.map f).repair g (c.map f) _ = ⟨p.ret.map (Store.map f),p.time⟩ at fix
    let ref := Cached.logged g x h (f c.entry.data)
    have step : Cached.logged g x (h+1) (forget (h+1) t) =
        ⟨⟨p.ret.map (Store.map f),match p.ret.map (Store.map f) with
          | .one _ => ref.ret.splits
          | .two a b => ⟨h,forget (h+1) t,a,b⟩::ref.ret.splits⟩,(Directory.seek x t.2.dir []).time+ref.time+p.time+10⟩ := by
      rw [Cached.logged]
      have sameSite : Directory.seek x (forget (h+1) t).dir [] = _ := site
      rw [sameSite]
      exact congrArg (fun up : TimeM ℕ (Growth (Store (Cached.Tree h))) =>
        (⟨⟨up.ret,match up.ret with
          | .one _ => ref.ret.splits
          | .two a b => ⟨h,forget (h+1) t,a,b⟩::ref.ret.splits⟩,
          (Directory.seek x t.2.dir []).time+ref.time+up.time+10⟩ : TimeM ℕ (Cached.Journal (h+1)))) fix
    rw [step]
    change (attach t.1 parent z.ret p.ret).result.map (forget (h+1)) = p.ret.map (Store.map f) ∧
      (attach t.1 parent z.ret p.ret).events.map Event.height = _ ∧
      (Directory.seek x t.2.dir []).time+z.time+p.time+16 = (Directory.seek x t.2.dir []).time+ref.time+p.time+10+6*(h+1)+2
    change z.time = ref.time+6*h+2 at time
    have et : z.ret.events.map Event.height = ref.ret.splits.map Cached.Split.height := events
    cases p.ret with
    | one a => exact ⟨rfl,et,by omega⟩
    | two a b => exact ⟨rfl,congrArg ((h+1)::·) et,by omega⟩

inductive Root
  | empty
  | live (h : ℕ) (t : Tree h)

def Root.forget : Root → Cached.Root
  | .empty => .empty
  | .live h t => .live h (Addressed.forget h t)

def pair (parent : ℕ) {h : ℕ} (a b : Tree h) : Tree (h+1) :=
  (parent,⟨2,Directory.link (.tip (entry h a)) (.tip (entry h b))⟩)

theorem forget_pair (parent : ℕ) {h : ℕ} (a b : Tree h) :
    forget (h+1) (pair parent a b) = Cached.Root.pair (forget h a) (forget h b) := by
  simp [pair,forget,Store.map,Directory.map_link,Directory.map,forget_entry,Cached.Root.pair]

structure State where
  root : Root
  fresh : ℕ

def empty : State := ⟨.empty,0⟩

/-- The spare root address is reserved before descending. It is published
only if the depth increases. Address names do not consume space. -/
def add (g : ℕ) (x : ℝ) (s : State) : TimeM ℕ (State × List Event) :=
  match s.root with
  | .empty => ⟨(⟨.live 0 (s.fresh,x),s.fresh+1⟩,[]),4⟩
  | .live h t =>
    let a := grow g x s.fresh (s.fresh+1) h t
    let root := match a.ret.result with | .one b => .live h b | .two p q => .live (h+1) (pair s.fresh p q)
    ⟨(⟨root,a.ret.fresh⟩,a.ret.events),a.time+10⟩

theorem add_sim (g : ℕ) (x : ℝ) (s : State) :
    let out := add g x s
    let ref := Cached.Root.add g x s.root.forget
    out.ret.1.root.forget = ref.ret ∧
      out.ret.2.map Event.height = (s.root.forget.splitEvents g x).map Cached.Split.height ∧
      out.time ≤ ref.time+8*s.root.forget.height+4 := by
  cases s with | mk root n =>
    cases root with
    | empty => exact ⟨rfl,rfl,by change 4 ≤ 2+8*0+4; decide⟩
    | live h t =>
      have ⟨same,ev,tm⟩ := grow_sim g x n (n+1) h t
      have ⟨bs,bt⟩ := Cached.logged_sim g x h (forget h t)
      let a := grow g x n (n+1) h t
      have tree : a.ret.result.map (forget h) = (Cached.grow g x h (forget h t)).ret := same.trans bs
      refine ⟨?_,ev,?_⟩
      · simp only [add,Root.forget,Cached.Root.add]
        change (match a.ret.result with | .one b => Root.live h b | .two p q => .live (h+1) (pair n p q)).forget = _
        rw [←tree]
        cases a.ret.result <;> simp [Growth.map,Cached.Root.finish,Root.forget,forget_pair]
      · change a.time+10 ≤ _+8+8*h+4; change a.time = _ at tm; omega

end DCH.IntervalTree.BTree.Addressed
