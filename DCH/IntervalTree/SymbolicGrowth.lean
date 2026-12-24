module

public import DCH.IntervalTree.SymbolicDirectory
public import DCH.IntervalTree.ExtentTable
import Mathlib.Tactic

/-! Addressed B-tree insertion over symbolic historical keys, with the
same child, split, and changed-extent streams as the real implementation.
The comparison cost is measured separately from the simulated real clock. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic
open Perturb Cslib.Algorithms.Lean BTree Filter

@[reducible] def Tree : ℕ → Type
  | 0 => ℕ × Leaf
  | h+1 => ℕ × Store (Tree h)

def realTree (tag : Point → ℕ) (η : ℝ) : (h : ℕ) → Tree h → Addressed.Tree h
  | 0,t => (t.1,t.2.value tag η)
  | h+1,t => (t.1,t.2.real (realTree tag η h) tag η)

def entry : (h : ℕ) → Tree h → Item (Tree h)
  | 0,t => ⟨t,t.2,t.2⟩
  | _+1,t => ⟨t,t.2.dir.low,t.2.dir.high⟩

@[simp] theorem entry_real (tag : Point → ℕ) (η : ℝ) (h : ℕ) (t : Tree h) :
    (entry h t).real (realTree tag η h) tag η = Addressed.entry h (realTree tag η h t) := by
  cases h <;> simp [entry,Item.real,realTree,Addressed.entry,Store.real]

structure Event where
  old : ℕ
  sibling : ℕ
  parent : ℕ
  leftHigh : Leaf
  rightLow : Leaf
  height : ℕ

def Event.real (tag : Point → ℕ) (η : ℝ) (e : Event) : Addressed.Event :=
  ⟨e.old,e.sibling,e.parent,(e.leftHigh.value tag η+e.rightLow.value tag η)/2,e.height⟩

structure Site where
  addr : ℕ
  height : ℕ
  lo : Leaf
  hi : Leaf

def Site.real (tag : Point → ℕ) (η : ℝ) (s : Site) : Addressed.Site :=
  ⟨s.addr,s.height,s.lo.value tag η,s.hi.value tag η⟩

def self (h : ℕ) (t : Tree h) : Site :=
  ⟨match h,t with | 0,p => p.1 | _+1,p => p.1,h,(entry h t).lo,(entry h t).hi⟩

@[simp] theorem self_real (tag : Point → ℕ) (η : ℝ) (h : ℕ) (t : Tree h) :
    (self h t).real tag η = Addressed.self h (realTree tag η h t) := by
  cases h <;> simp [self,Site.real,Addressed.self,entry,Addressed.id,Addressed.entry,realTree,Store.real]

structure Batch (h : ℕ) where
  result : Growth (Tree h)
  events : List Event
  fresh : ℕ

def Batch.real {h} (tag : Point → ℕ) (η : ℝ) (b : Batch h) : Addressed.Batch h :=
  ⟨b.result.map (realTree tag η h),b.events.map (Event.real tag η),b.fresh⟩

def attach {h : ℕ} (old parent : ℕ) (b : Batch h) : Growth (Store (Tree h)) → Batch (h+1)
  | .one a => ⟨.one (old,a),b.events,b.fresh⟩
  | .two a r => ⟨.two (old,a) (b.fresh,r),⟨old,b.fresh,parent,a.dir.high,r.dir.low,h+1⟩::b.events,b.fresh+1⟩

theorem attach_real {h} (tag : Point → ℕ) (η : ℝ) (old parent : ℕ) (b : Batch h)
    (g : Growth (Store (Tree h))) :
    (attach old parent b g).real tag η = Addressed.attach old parent (b.real tag η)
      (g.map (Store.real (realTree tag η h) tag η)) := by
  cases g <;> simp [attach,Addressed.attach,Batch.real,Event.real,Store.real,Growth.map,realTree]

def writeRoots (h : ℕ) (v : Growth (Tree h)) (tail : List Site) : List Site :=
  match v with
  | .one a => self h a::tail
  | .two a b => self h a::self h b::tail

theorem writeRoots_real (tag : Point → ℕ) (η : ℝ) (h : ℕ) (v : Growth (Tree h)) (tail : List Site) :
    (writeRoots h v tail).map (Site.real tag η) =
      Addressed.writeRoots h (v.map (realTree tag η h)) (tail.map (Site.real tag η)) := by
  cases v <;> simp [writeRoots,Addressed.writeRoots,Growth.map]

structure Log (h : ℕ) where
  batch : Batch h
  writes : List Site
  clock : ℕ

def Log.real {h} (tag : Point → ℕ) (η : ℝ) (b : Log h) : TimeM ℕ (Addressed.Batch h × List Addressed.Site) :=
  ⟨(b.batch.real tag η,b.writes.map (Site.real tag η)),b.clock⟩

def initial (x : Leaf) (t : Tree 0) (fresh : ℕ) (test : Ordering) : Log 0 :=
  let b := match test with
    | .eq => (⟨.one t,[],fresh⟩ : Batch 0)
    | .lt => ⟨.two (fresh,x) t,[],fresh+1⟩
    | .gt => ⟨.two t (fresh,x),[],fresh+1⟩
  ⟨b,writeRoots 0 b.result [],if test = .eq then 9 else 10⟩

def growWrites (exp : Point → ℕ) (g : ℕ) (x : Leaf) (parent fresh : ℕ) :
    (h : ℕ) → Tree h → TimeM ℕ (Log h)
  | 0,t =>
    let cmp := compare exp (.key x.atom) (.key t.2.atom)
    let z := initial x t fresh cmp.ret
    ⟨z,cmp.time+z.clock⟩
  | h+1,t =>
    let p := Page.seek exp (.key x.atom) t.2.dir []
    let i := growWrites exp g x t.1 fresh h p.ret.1.entry.data
    let u := t.2.repair g p.ret.1 (i.ret.batch.result.map (entry h))
    let b := attach t.1 parent i.ret.batch u.ret
    ⟨⟨b,writeRoots (h+1) b.result i.ret.writes,p.ret.2+i.ret.clock+u.time+21⟩,p.time+i.time+u.time+21⟩

theorem growWrites_real (tag : Point → ℕ) (g : ℕ) (x : Leaf) (parent fresh h : ℕ) (t : Tree h) :
    let out := growWrites (powers tag) g x parent fresh h t
    out.time ≤ (budget 3+2)*out.ret.clock ∧
    ∀ᶠ η in PositiveLimit, Addressed.growWrites g (x.value tag η) parent fresh h (realTree tag η h t) =
      out.ret.real tag η := by
  induction h generalizing parent fresh with
  | zero =>
    let cmp := compare (powers tag) (.key x.atom) (.key t.2.atom)
    obtain ⟨tc,ts⟩ := compare_spec (a := .key x.atom) (b := .key t.2.atom) (d:=3) x.bound t.2.bound tag
    change cmp.time ≤ budget 3 at tc
    have len : 1 ≤ (initial x t fresh cmp.ret).clock := by cases cmp.ret <;> simp [initial]
    have times := Nat.mul_le_mul_left (budget 3) len
    refine ⟨by change cmp.time+(initial x t fresh cmp.ret).clock ≤ _*(initial x t fresh cmp.ret).clock; nlinarith,?_⟩
    filter_upwards [ts] with η hs
    have eq := Page.is_eq hs
    have lt := Page.is_lt hs
    change (cmp.ret = .eq ↔ (x.value tag η) = (t.2.value tag η)) at eq
    change (cmp.ret = .lt ↔ (x.value tag η) < (t.2.value tag η)) at lt
    change Addressed.growWrites _ _ _ _ 0 _ = (initial x t fresh cmp.ret).real tag η
    cases o : cmp.ret <;>
      simp_all [initial,Addressed.growWrites,Addressed.grow,Log.real,Batch.real,realTree,writeRoots_real,Growth.map]
    simp [not_lt_of_ge lt]
  | succ h ih =>
    let p := Page.seek (powers tag) (.key x.atom) t.2.dir []
    let i := growWrites (powers tag) g x t.1 fresh h p.ret.1.entry.data
    let u := t.2.repair g p.ret.1 (i.ret.batch.result.map (entry h))
    let b := attach t.1 parent i.ret.batch u.ret
    obtain ⟨pt,ps⟩ := Page.seek_real (β := Addressed.Tree h) tag (.key x.atom) x.bound t.2.dir []
    obtain ⟨it,is_⟩ := ih t.1 fresh p.ret.1.entry.data
    change p.time ≤ (budget 3+2)*p.ret.2 at pt
    change i.time ≤ (budget 3+2)*i.ret.clock at it
    refine ⟨by change p.time+i.time+u.time+21 ≤ _*(p.ret.2+i.ret.clock+u.time+21)
               nlinarith only [pt,it,Nat.zero_le ((budget 3)*u.time),Nat.zero_le (budget 3),Nat.zero_le u.time],?_⟩
    filter_upwards [ps,is_] with η se child
    let f := realTree tag η h
    have seek : Directory.seek (x.value tag η) (t.2.dir.real f tag η) [] =
        ⟨p.ret.1.real f tag η,p.ret.2⟩ := se f
    change Addressed.growWrites g (x.value tag η) t.1 fresh h (f p.ret.1.entry.data) = i.ret.real tag η at child
    have repair := Store.repair_real f tag η g t.2 p.ret.1 (i.ret.batch.result.map (entry h))
    have entries : (i.ret.batch.result.map (entry h)).map (Item.real f tag η) =
        (i.ret.batch.result.map f).map (Addressed.entry h) := by cases i.ret.batch.result <;> simp [Growth.map,f]
    rw [entries] at repair
    have ar := attach_real tag η t.1 parent i.ret.batch u.ret
    change b.real tag η = _ at ar
    have writes := writeRoots_real tag η (h+1) b.result i.ret.writes
    simp only [Addressed.growWrites,realTree]
    change (let pos := Directory.seek _ (t.2.dir.real f tag η) []
            let ch := Addressed.growWrites g _ t.1 fresh h pos.ret.entry.data
            let parentFix := (t.2.real f tag η).repair g pos.ret (ch.ret.1.result.map (Addressed.entry h))
            let next := Addressed.attach t.1 parent ch.ret.1 parentFix.ret
            (⟨(next,Addressed.writeRoots (h+1) next.result ch.ret.2),pos.time+ch.time+parentFix.time+21⟩ : TimeM ℕ _)) =
      ⟨(b.real tag η,(writeRoots (h+1) b.result i.ret.writes).map (Site.real tag η)),p.ret.2+i.ret.clock+u.time+21⟩
    rw [seek]
    simp only [show (p.ret.1.real f tag η).entry.data = f p.ret.1.entry.data from rfl,child]
    change (⟨(Addressed.attach t.1 parent (i.ret.batch.real tag η)
      ((t.2.real f tag η).repair g (p.ret.1.real f tag η) ((i.ret.batch.result.map f).map (Addressed.entry h))).ret,
      Addressed.writeRoots (h+1) (Addressed.attach t.1 parent (i.ret.batch.real tag η)
        ((t.2.real f tag η).repair g (p.ret.1.real f tag η) ((i.ret.batch.result.map f).map (Addressed.entry h))).ret).result
        (i.ret.writes.map (Site.real tag η))),p.ret.2+i.ret.clock+
        ((t.2.real f tag η).repair g (p.ret.1.real f tag η) ((i.ret.batch.result.map f).map (Addressed.entry h))).time+21⟩ : TimeM ℕ _) = _
    rw [repair]
    change (⟨(Addressed.attach t.1 parent (i.ret.batch.real tag η) (u.ret.map (Store.real f tag η)),
      Addressed.writeRoots (h+1) (Addressed.attach t.1 parent (i.ret.batch.real tag η) (u.ret.map (Store.real f tag η))).result
        (i.ret.writes.map (Site.real tag η))),_⟩ : TimeM ℕ _) = _
    rw [←ar,writes]; rfl

end DCH.IntervalTree.Sentinels.Symbolic
