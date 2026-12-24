module

public import DCH.Parametric.RecordPages
import Mathlib.Tactic

/-! Tagged reads and writes along the actual addressed B-tree insertion. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.RecordKeys
open Parametric Cslib.Algorithms.Lean BTree
open scoped Classical

@[reducible] def Tree : ℕ → Type
  | 0 => ℕ × Key
  | h+1 => ℕ × Store (Tree h)

def treeNamed (tag : Point→ℕ) : (h : ℕ)→Symbolic.Tree h→Tree h
  | 0,t => (t.1,Key.named tag t.2)
  | h+1,t => (t.1,Store.named tag (treeNamed tag h) t.2)

def entry : (h : ℕ) → Tree h → Item (Tree h)
  | 0,t => ⟨t,t.2,t.2⟩
  | _+1,t => ⟨t,t.2.dir.low,t.2.dir.high⟩

@[simp] theorem entry_named (tag : Point→ℕ) (h : ℕ) (t : Symbolic.Tree h) :
    entry h (treeNamed tag h t)=Item.named tag (treeNamed tag h) (Symbolic.entry h t) := by
  cases h <;> simp [entry,treeNamed,Symbolic.entry,Store.named,Item.named]
structure Event where
  old : ℕ
  sibling : ℕ
  parent : ℕ
  leftHigh : Key
  rightLow : Key
  height : ℕ

structure Site where
  addr : ℕ
  height : ℕ
  lo : Key
  hi : Key

def self (h : ℕ) (t : Tree h) : Site :=
  ⟨match h,t with | 0,p => p.1 | _+1,p => p.1,h,(entry h t).lo,(entry h t).hi⟩

def Event.named (tag : Point→ℕ) (e : Symbolic.Event) : Event :=
  ⟨e.old,e.sibling,e.parent,Key.named tag e.leftHigh,Key.named tag e.rightLow,e.height⟩
def Site.named (tag : Point→ℕ) (s : Symbolic.Site) : Site :=
  ⟨s.addr,s.height,Key.named tag s.lo,Key.named tag s.hi⟩
@[simp] theorem self_named (tag : Point→ℕ) (h : ℕ) (t : Symbolic.Tree h) :
    self h (treeNamed tag h t)=Site.named tag (Symbolic.self h t) := by
  cases h <;> simp [self,Symbolic.self,treeNamed,Site.named,entry,Symbolic.entry,Store.named]
structure Batch (h : ℕ) where
  result : Growth (Tree h)
  events : List Event
  fresh : ℕ

def attach {h : ℕ} (old parent : ℕ) (b : Batch h) : Growth (Store (Tree h)) → Batch (h+1)
  | .one a => ⟨.one (old,a),b.events,b.fresh⟩
  | .two a r => ⟨.two (old,a) (b.fresh,r),⟨old,b.fresh,parent,a.dir.high,r.dir.low,h+1⟩::b.events,b.fresh+1⟩

def writeRoots (h : ℕ) (v : Growth (Tree h)) (tail : List Site) : List Site :=
  match v with
  | .one a => self h a::tail
  | .two a b => self h a::self h b::tail

def Batch.named {h} (tag : Point→ℕ) (b : Symbolic.Batch h) : Batch h :=
  ⟨b.result.map (treeNamed tag h),b.events.map (Event.named tag),b.fresh⟩

theorem attach_named {h} (tag : Point→ℕ) (old parent : ℕ) (b : Symbolic.Batch h)
    (g : Growth (Symbolic.Store (Symbolic.Tree h))) :
    attach old parent (Batch.named tag b) (g.map (Store.named tag (treeNamed tag h)))=Batch.named tag (Symbolic.attach old parent b g) := by
  cases g <;> simp [attach,Symbolic.attach,Batch.named,treeNamed,Event.named,Store.named,Growth.map]

theorem roots_named (tag : Point→ℕ) (h : ℕ) (v : Growth (Symbolic.Tree h)) (ws : List Symbolic.Site) :
    writeRoots h (v.map (treeNamed tag h)) (ws.map (Site.named tag))=(Symbolic.writeRoots h v ws).map (Site.named tag) := by
  cases v <;> simp [writeRoots,Symbolic.writeRoots,Growth.map]
structure Log (h : ℕ) where
  batch : Batch h
  writes : List Site
  clock : ℕ

def initial (x : Key) (t : Tree 0) (fresh : ℕ) (test : Ordering) : Log 0 :=
  let b := match test with
    | .eq => (⟨.one t,[],fresh⟩ : Batch 0)
    | .lt => ⟨.two (fresh,x) t,[],fresh+1⟩
    | .gt => ⟨.two t (fresh,x),[],fresh+1⟩
  ⟨b,writeRoots 0 b.result [],if test = .eq then 9 else 10⟩

def Log.named {h} (tag : Point→ℕ) (z : Symbolic.Log h) : Log h :=
  ⟨Batch.named tag z.batch,z.writes.map (Site.named tag),z.clock⟩

theorem initial_named (tag : Point→ℕ) (x : Leaf) (t : Symbolic.Tree 0) (fresh : ℕ) (o : Ordering) :
    initial (Key.named tag x) (treeNamed tag 0 t) fresh o=Log.named tag (Symbolic.initial x t fresh o) := by
  cases o <;> rfl
def growWrites (g : ℕ) (x : Key) (parent fresh : ℕ) :
    (h : ℕ) → Tree h → TimeM ℕ (Log h)
  | 0,t =>
    let cmp := test (.key x) (.key t.2)
    let z := initial x t fresh cmp.ret
    ⟨z,cmp.time+z.clock⟩
  | h+1,t =>
    let p := Page.seek x t.2.dir []
    let i := growWrites g x t.1 fresh h p.ret.1.entry.data
    let u := t.2.repair g p.ret.1 (i.ret.batch.result.map (entry h))
    let b := attach t.1 parent i.ret.batch u.ret
    ⟨⟨b,writeRoots (h+1) b.result i.ret.writes,p.ret.2+i.ret.clock+u.time+21⟩,p.time+i.time+u.time+21⟩


theorem grow_named (tag : Point→ℕ) (g : ℕ) (x : Leaf) (parent fresh h : ℕ) (t : Symbolic.Tree h) :
    let z := Symbolic.growWrites (powers tag) g x parent fresh h t
    growWrites g (Key.named tag x) parent fresh h (treeNamed tag h t)=⟨Log.named tag z.ret,z.time⟩ := by
  induction h generalizing parent fresh with
  | zero =>
    simp only [growWrites,Symbolic.growWrites,treeNamed,test_kk]
    have ini := initial_named tag x t fresh (compare (powers tag) (.key x.atom) (.key t.2.atom)).ret
    change initial _ (_,_) _ _=_ at ini
    rw [ini];rfl
  | succ h ih =>
    let q := Symbolic.Page.seek (powers tag) (.key x.atom) t.2.dir []
    let i := Symbolic.growWrites (powers tag) g x t.1 fresh h q.ret.1.entry.data
    let u := Symbolic.Store.repair g t.2 q.ret.1 (i.ret.batch.result.map (Symbolic.entry h))
    have seek := Page.seek_named tag (treeNamed tag h) x t.2.dir []
    have kid := ih t.1 fresh q.ret.1.entry.data
    have fix_ := Store.repair_named tag (treeNamed tag h) g t.2 q.ret.1 (i.ret.batch.result.map (Symbolic.entry h))
    have entries : (i.ret.batch.result.map (treeNamed tag h)).map (entry h)=
        (i.ret.batch.result.map (Symbolic.entry h)).map (Item.named tag (treeNamed tag h)) := by
      cases i.ret.batch.result <;> simp [Growth.map]
    change Page.seek _ _ []=⟨(Page.Focus.named tag (treeNamed tag h) q.ret.1,q.ret.2),q.time⟩ at seek
    change growWrites _ _ _ _ _ _=⟨Log.named tag i.ret,i.time⟩ at kid
    change Store.repair _ _ _ _=⟨u.ret.map (Store.named tag (treeNamed tag h)),u.time⟩ at fix_
    simp only [growWrites,Symbolic.growWrites,treeNamed,Store.named,seek,Page.Focus.named,Item.named,kid]
    have useFix : Store.repair g (Store.named tag (treeNamed tag h) t.2) (Page.Focus.named tag (treeNamed tag h) q.ret.1)
        ((i.ret.batch.result.map (treeNamed tag h)).map (entry h))=⟨u.ret.map (Store.named tag (treeNamed tag h)),u.time⟩ := by
      rw [entries,fix_]
    simp only [Log.named,Batch.named] at *
    simp only [Store.named,Page.Focus.named,Item.named] at useFix
    rw [useFix];dsimp only
    have atch := attach_named tag t.1 parent i.ret.batch u.ret
    simp only [Batch.named] at atch
    rw [atch]
    exact congrArg (fun ws => (⟨⟨Batch.named tag (Symbolic.attach t.1 parent i.ret.batch u.ret),ws,
      q.ret.2+i.ret.clock+u.time+21⟩,q.time+i.time+u.time+21⟩ : TimeM ℕ (Log (h+1)))) (roots_named ..)
end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys
