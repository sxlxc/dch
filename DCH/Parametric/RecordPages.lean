module

public import DCH.Parametric.RecordReports
import Mathlib.Tactic

/-! The addressed page directory retains tagged endpoint records through
every link, two-way zipper and overflow. In the scaled clock each base
unit covers the constant field reads in a local predicate. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.RecordKeys
open Cslib.Algorithms.Lean BTree
open scoped Classical

def test (a b : Cut) := compare (fun p => lookup p (a.origin++b.origin)) a.logical b.logical

theorem test_ok (tag : Point→ℕ) (a b : Cut) (va : ∀ r∈a.origin,r.Valid tag) (vb : ∀ r∈b.origin,r.Valid tag) :
    test a b=compare (powers tag) a.logical b.logical :=
  Support.compare_eq (S:=area (a.origin++b.origin))
    (fun _ m => lookup_valid (fun r mem => (List.mem_append.mp mem).elim (va r) (vb r)) m)
    (a.support (fun _ m => List.mem_append_left _ m)) (b.support (fun _ m => List.mem_append_right _ m))

theorem test_kk (tag : Point→ℕ) (a b : Leaf) :
    test (.key (Key.named tag a)) (.key (Key.named tag b))=compare (powers tag) (.key a.atom) (.key b.atom) := by
  rw [test_ok tag (.key (Key.named tag a)) (.key (Key.named tag b)) (Key.named_valid tag a) (Key.named_valid tag b)]
  simp only [Cut.logical,Key.project]

theorem test_ks (tag : Point→ℕ) (a b c : Leaf) :
    test (.key (Key.named tag a)) (.separator (Key.named tag b) (Key.named tag c))=
      compare (powers tag) (.key a.atom) (.separator b.atom c.atom) := by
  rw [test_ok tag (.key (Key.named tag a)) (.separator (Key.named tag b) (Key.named tag c)) (Key.named_valid tag a) (fun r m => (List.mem_append.mp m).elim (Key.named_valid tag b _) (Key.named_valid tag c _))]
  simp only [Cut.logical,Key.project]

theorem test_sk (tag : Point→ℕ) (a b c : Leaf) :
    test (.separator (Key.named tag a) (Key.named tag b)) (.key (Key.named tag c))=
      compare (powers tag) (.separator a.atom b.atom) (.key c.atom) := by
  rw [test_ok tag (.separator (Key.named tag a) (Key.named tag b)) (.key (Key.named tag c)) (fun r m => (List.mem_append.mp m).elim (Key.named_valid tag a _) (Key.named_valid tag b _)) (Key.named_valid tag c)]
  simp only [Cut.logical,Key.project]

structure Item (α : Type*) where
  data : α
  lo : Key
  hi : Key

def Item.named {α β} (tag : Point→ℕ) (f : α→β) (e : Symbolic.Item α) :
    Item β := ⟨f e.data,Key.named tag e.lo,Key.named tag e.hi⟩

inductive Page (α : Type*)
  | tip (v : Item α)
  | fork (low high leftHigh rightLow : Key) (left right : Page α)

namespace Page
variable {α β : Type*}
def named (tag : Point→ℕ) (f : α→β) : Symbolic.Page α→Page β
  | .tip a => .tip (Item.named tag f a)
  | .fork lo hi a b l r => .fork (Key.named tag lo) (Key.named tag hi) (Key.named tag a) (Key.named tag b) (named tag f l) (named tag f r)

def low : Page α → Key | .tip e => e.lo | .fork lo _ _ _ _ _ => lo
def high : Page α → Key | .tip e => e.hi | .fork _ hi _ _ _ _ => hi

def link (l r : Page α) := fork l.low r.high l.high r.low l r

@[simp] theorem low_named (tag : Point→ℕ) (f : α→β) (p : Symbolic.Page α) :
    (named tag f p).low=Key.named tag p.low := by cases p <;> rfl
@[simp] theorem high_named (tag : Point→ℕ) (f : α→β) (p : Symbolic.Page α) :
    (named tag f p).high=Key.named tag p.high := by cases p <;> rfl
@[simp] theorem link_named (tag : Point→ℕ) (f : α→β) (a b : Symbolic.Page α) :
    link (named tag f a) (named tag f b)=named tag f (Symbolic.Page.link a b) := by simp [link,Symbolic.Page.link,named]

def pairs : List (Page α) → TimeM ℕ (List (Page α))
  | [] => ⟨[],1⟩
  | [a] => ⟨[a],1⟩
  | a::b::xs => let z := pairs xs; ⟨link a b::z.ret,z.time+6⟩
theorem pairs_named (tag : Point→ℕ) (f : α→β) (xs : List (Symbolic.Page α)) :
    pairs (xs.map (named tag f))=⟨(Symbolic.Page.pairs xs).ret.map (named tag f),(Symbolic.Page.pairs xs).time⟩ := by
  induction xs using Symbolic.Page.pairs.induct with
  | case1 | case2 => rfl
  | case3 a b xs ih => simp [pairs,Symbolic.Page.pairs,ih]

private theorem pairs_size (xs : List (Page α)) : (pairs xs).ret.length ≤ xs.length := by
  induction xs using pairs.induct with
  | case1 | case2 => rfl
  | case3 a b xs ih => simp only [pairs,List.length_cons];omega

def collapse (fallback : Page α) (xs : List (Page α)) : TimeM ℕ (Page α) :=
  match xs with
  | [] => ⟨fallback,1⟩
  | [p] => ⟨p,1⟩
  | a::b::xs =>
    let pass := pairs (a::b::xs)
    let next := collapse fallback pass.ret
    ⟨next.ret,pass.time+next.time+1⟩
termination_by xs.length
decreasing_by simp only [pairs,List.length_cons];have := pairs_size xs;omega

theorem collapse_named (tag : Point→ℕ) (f : α→β) (p : Symbolic.Page α) (xs : List (Symbolic.Page α)) :
    collapse (named tag f p) (xs.map (named tag f))=⟨named tag f (Symbolic.Page.collapse p xs).ret,(Symbolic.Page.collapse p xs).time⟩ := by
  induction xs using Symbolic.Page.collapse.induct p with
  | case1 | case2 => simp [collapse,Symbolic.Page.collapse]
  | case3 a b xs pass ih =>
    have part := pairs_named tag f (a::b::xs)
    simp only [List.map_cons] at part
    simp only [List.map_cons,collapse,Symbolic.Page.collapse,part,ih,pass]

def build (fallback : Item α) (xs : List (Item α)) : TimeM ℕ (Page α) :=
  let built := collapse (.tip fallback) (xs.map tip)
  ⟨built.ret,built.time+xs.length+1⟩
theorem build_named (tag : Point→ℕ) (f : α→β) (fallback : Symbolic.Item α) (xs : List (Symbolic.Item α)) :
    build (Item.named tag f fallback) (xs.map (Item.named tag f))=
      ⟨named tag f (Symbolic.Page.build fallback xs).ret,(Symbolic.Page.build fallback xs).time⟩ := by
  have tips : (xs.map (Item.named tag f)).map tip=(xs.map Symbolic.Page.tip).map (named tag f) := by simp [Function.comp_def,named]
  simp only [build,Symbolic.Page.build,tips,List.length_map]
  rw [show tip (Item.named tag f fallback)=named tag f (.tip fallback) from rfl,collapse_named]

inductive Frame (α : Type*) | left (sibling : Page α) | right (sibling : Page α)
def Frame.enclose : Frame α → Page α → Page α
  | .left r,l | .right l,r => link l r
structure Focus (α : Type*) where
  entry : Item α
  path : List (Frame α)
def Frame.named (tag : Point→ℕ) (f : α→β) : Symbolic.Page.Frame α→Frame β
  | .left d => .left (Page.named tag f d) | .right d => .right (Page.named tag f d)
def Focus.named (tag : Point→ℕ) (f : α→β) (c : Symbolic.Page.Focus α) : Focus β :=
  ⟨Item.named tag f c.entry,c.path.map (Frame.named tag f)⟩

def seek (x : Key) : Page α → List (Frame α) → TimeM ℕ (Focus α × ℕ)
  | .tip e,fs => ⟨(⟨e,fs⟩,1),1⟩
  | .fork _ _ a b l r,fs =>
    let test := RecordKeys.test (.key x) (.separator a b)
    let z := if test.ret = .lt then seek x l (.left r::fs) else seek x r (.right l::fs)
    ⟨(z.ret.1,z.ret.2+2),z.time+test.time+2⟩
theorem seek_named (tag : Point→ℕ) (f : α→β) (x : Leaf) (p : Symbolic.Page α) (fs : List (Symbolic.Page.Frame α)) :
    let z := Symbolic.Page.seek (powers tag) (.key x.atom) p fs
    seek (Key.named tag x) (named tag f p) (fs.map (Frame.named tag f))=⟨(Focus.named tag f z.ret.1,z.ret.2),z.time⟩ := by
  induction p generalizing fs with
  | tip => rfl
  | fork lo hi a b l r il ir =>
    simp only [seek,Symbolic.Page.seek,named,test_ks]
    split
    · have next := il (.left r::fs);simp only [List.map_cons,Frame.named] at next;rw [next]
    · have next := ir (.right l::fs);simp only [List.map_cons,Frame.named] at next;rw [next]

def close : List (Frame α) → Page α → TimeM ℕ (Page α)
  | [],p => ⟨p,1⟩
  | f::fs,p => let z := close fs (f.enclose p); ⟨z.ret,z.time+5⟩
theorem close_named (tag : Point→ℕ) (f : α→β) (fs : List (Symbolic.Page.Frame α)) (p : Symbolic.Page α) :
    close (fs.map (Frame.named tag f)) (named tag f p)=⟨named tag f (Symbolic.Page.close fs p).ret,(Symbolic.Page.close fs p).time⟩ := by
  have enc (a : Symbolic.Page.Frame α) (p : Symbolic.Page α) :
      (Frame.named tag f a).enclose (named tag f p)=named tag f (a.enclose p) := by cases a <;> simp [Frame.named,Frame.enclose,Symbolic.Page.Frame.enclose]
  induction fs generalizing p with | nil => rfl | cons x xs ih => simp [close,Symbolic.Page.close,enc,ih]

def collect : Page α → List (Item α) → TimeM ℕ (List (Item α))
  | .tip e,xs => ⟨e::xs,1⟩
  | .fork _ _ _ _ l r,xs => let b := collect r xs; let f := collect l b.ret; ⟨f.ret,f.time+b.time+1⟩
theorem collect_named (tag : Point→ℕ) (f : α→β) (p : Symbolic.Page α) (xs : List (Symbolic.Item α)) :
    collect (named tag f p) (xs.map (Item.named tag f))=
      ⟨(Symbolic.Page.collect p xs).ret.map (Item.named tag f),(Symbolic.Page.collect p xs).time⟩ := by
  induction p generalizing xs with | tip => rfl | fork _ _ _ _ l r il ir => simp [collect,Symbolic.Page.collect,named,il,ir]

end Page
structure Store (α : Type*) where
  arity : ℕ
  dir : Page α
namespace Store
variable {α β : Type*}
def named (tag : Point→ℕ) (f : α→β) (p : Symbolic.Store α) : Store β := ⟨p.arity,Page.named tag f p.dir⟩

def pack (fallback : Item α) (xs : List (Item α)) (n : ℕ) : TimeM ℕ (Store α) :=
  let b := Page.build fallback xs
  ⟨⟨n,b.ret⟩,b.time+1⟩

def repair (g : ℕ) (p : Store α) (site : Page.Focus α) : Growth (Item α) → TimeM ℕ (Growth (Store α))
  | .one a => let q := Page.close site.path (.tip a); ⟨.one ⟨p.arity,q.ret⟩,q.time+2⟩
  | .two a b =>
    let q := Page.close site.path (Page.link (.tip a) (.tip b))
    let xs := Page.collect q.ret []
    if p.arity < 2*g then
      let fresh := pack a xs.ret (p.arity+1)
      ⟨.one fresh.ret,q.time+xs.time+fresh.time+9⟩
    else
      let l := pack a (xs.ret.take g) g
      let r := pack b (xs.ret.drop g) (p.arity+1-g)
      ⟨.two l.ret r.ret,q.time+xs.time+2*g+l.time+r.time+12⟩

theorem pack_named (tag : Point→ℕ) (f : α→β) (fallback : Symbolic.Item α) (xs : List (Symbolic.Item α)) (n) :
    pack (Item.named tag f fallback) (xs.map (Item.named tag f)) n=⟨named tag f (Symbolic.Store.pack fallback xs n).ret,(Symbolic.Store.pack fallback xs n).time⟩ := by
  simp [pack,Symbolic.Store.pack,Page.build_named,named]

theorem repair_named (tag : Point→ℕ) (f : α→β) (g : ℕ) (p : Symbolic.Store α) (c : Symbolic.Page.Focus α) (u : Growth (Symbolic.Item α)) :
    repair g (named tag f p) (Page.Focus.named tag f c) (u.map (Item.named tag f))=
      ⟨(Symbolic.Store.repair g p c u).ret.map (named tag f),(Symbolic.Store.repair g p c u).time⟩ := by
  cases u with
  | one a =>
    have cl := Page.close_named tag f c.path (.tip a)
    simp only [Page.named] at cl
    simp [repair,Symbolic.Store.repair,named,Page.Focus.named,Growth.map,cl]
  | two a b =>
    let ab := Symbolic.Page.link (.tip a) (.tip b)
    have cl := Page.close_named tag f c.path ab
    have en := Page.collect_named tag f (Symbolic.Page.close c.path ab).ret []
    simp only [List.map_nil] at en
    change Page.close _ (Page.link (.tip (Item.named tag f a)) (.tip (Item.named tag f b)))=_ at cl
    simp only [repair,Symbolic.Store.repair,named,Page.Focus.named,Growth.map,cl,en,←List.map_take,←List.map_drop,pack_named]
    split <;> rfl

end Store
end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys
