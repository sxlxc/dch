module

public import DCH.IntervalTree.EncodedPredicate
public import DCH.IntervalTree.DirectoryMap
import Mathlib.Tactic

/-! A cached routing page whose endpoints retain their input-pair
provenance. Directory edits only copy leaf keys and make separators.
Specialization commutes with rebalancing, including every copied tree
field and the number of structural operations. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic
open Perturb Cslib.Algorithms.Lean BTree Filter

inductive Leaf
  | zero
  | bottom
  | top
  | crossing (edge : HistoricalKey.Edge)

def Leaf.atom : Leaf → Atom
  | .zero => .finite (.scalar 0)
  | .bottom => .bottom
  | .top => .top
  | .crossing e => Symbolic.crossing e

def Leaf.value (a : Leaf) := a.atom.value

theorem Leaf.bound (l : Leaf) : l.atom.Bounded 3 := by
  cases l with
  | crossing e => exact crossing_bound e
  | zero => exact Nat.zero_le _
  | top | bottom => trivial

structure Item (α : Type*) where
  data : α
  lo : Leaf
  hi : Leaf

def Item.real {α β : Type*} (v : α → β) (tag : Point → ℕ) (η : ℝ) (e : Item α) : Child β :=
  ⟨v e.data,e.lo.value tag η,e.hi.value tag η⟩

inductive Page (α : Type*)
  | tip (v : Item α)
  | fork (low high : Leaf) (leftHigh rightLow : Leaf) (left right : Page α)

namespace Page
variable {α β : Type*}

def low : Page α → Leaf | .tip e => e.lo | .fork lo _ _ _ _ _ => lo
def high : Page α → Leaf | .tip e => e.hi | .fork _ hi _ _ _ _ => hi

def link (l r : Page α) := fork l.low r.high l.high r.low l r

def real (v : α → β) (tag : Point → ℕ) (η : ℝ) : Page α → Directory β
  | .tip e => .tip (e.real v tag η)
  | .fork lo hi a b l r =>
    .fork (lo.value tag η) (hi.value tag η) ((a.value tag η+b.value tag η)/2) (real v tag η l) (real v tag η r)

@[simp] theorem low_real (v : α → β) (tag : Point → ℕ) (η : ℝ) (d : Page α) :
    (real v tag η d).low = d.low.value tag η := by cases d <;> rfl
@[simp] theorem high_real (v : α → β) (tag : Point → ℕ) (η : ℝ) (d : Page α) :
    (real v tag η d).high = d.high.value tag η := by cases d <;> rfl
@[simp] theorem real_link (v : α → β) (tag : Point → ℕ) (η : ℝ) (l r : Page α) :
    real v tag η (link l r) = Directory.link (real v tag η l) (real v tag η r) := by
  simp [link,real,Directory.link]

def pairs : List (Page α) → TimeM ℕ (List (Page α))
  | [] => ⟨[],1⟩
  | [a] => ⟨[a],1⟩
  | a::b::xs => let z := pairs xs; ⟨link a b::z.ret,z.time+6⟩

theorem pairs_real (v : α → β) (tag : Point → ℕ) (η : ℝ) (xs : List (Page α)) :
    Directory.pairs (xs.map (real v tag η)) = ⟨(pairs xs).ret.map (real v tag η),(pairs xs).time⟩ := by
  induction xs using pairs.induct with
  | case1 | case2 => rfl
  | case3 a b xs ih => simp [pairs,Directory.pairs,ih]

private theorem shrink (a b : Page α) (xs : List (Page α)) :
    (pairs (a::b::xs)).ret.length < (a::b::xs).length := by
  let f : Page α → Directory α := real id (fun _ => 0) 0
  have h := (Directory.pairs_spec ((a::b::xs).map f)).2.1
  rw [show Directory.pairs ((a::b::xs).map f)=_ from pairs_real id (fun _ => 0) 0 _] at h
  simp only [List.length_map,List.length_cons] at h ⊢
  omega

def collapse (fallback : Page α) (xs : List (Page α)) : TimeM ℕ (Page α) :=
  match xs with
  | [] => ⟨fallback,1⟩
  | [p] => ⟨p,1⟩
  | a::b::xs =>
    let pass := pairs (a::b::xs)
    let next := collapse fallback pass.ret
    ⟨next.ret,pass.time+next.time+1⟩
termination_by xs.length
decreasing_by exact shrink ..

theorem collapse_real (v : α → β) (tag : Point → ℕ) (η : ℝ) (fallback : Page α) (xs : List (Page α)) :
    Directory.collapse (real v tag η fallback) (xs.map (real v tag η)) =
      ⟨real v tag η (collapse fallback xs).ret,(collapse fallback xs).time⟩ := by
  induction xs using collapse.induct fallback with
  | case1 | case2 => simp [collapse,Directory.collapse]
  | case3 a b xs pass ih =>
    have step := pairs_real v tag η (a::b::xs)
    simp only [List.map_cons] at step
    simp only [List.map_cons,collapse,Directory.collapse,step,ih,pass]

def build (fallback : Item α) (xs : List (Item α)) : TimeM ℕ (Page α) :=
  let built := collapse (.tip fallback) (xs.map tip)
  ⟨built.ret,built.time+xs.length+1⟩

theorem build_real (v : α → β) (tag : Point → ℕ) (η : ℝ) (fallback : Item α) (xs : List (Item α)) :
    Directory.build (fallback.real v tag η) (xs.map (Item.real v tag η)) =
      ⟨real v tag η (build fallback xs).ret,(build fallback xs).time⟩ := by
  have tips : (xs.map (Item.real v tag η)).map Directory.tip = (xs.map tip).map (real v tag η) := by
    simp [Function.comp_def,real]
  simp only [build,Directory.build,tips,List.length_map]
  rw [show Directory.tip (fallback.real v tag η) = real v tag η (.tip fallback) from rfl,collapse_real]

inductive Frame (α : Type*) | left (sibling : Page α) | right (sibling : Page α)
def Frame.real (v : α → β) (tag : Point → ℕ) (η : ℝ) : Frame α → Directory.Frame β
  | .left p => .left (p.real v tag η)
  | .right p => .right (p.real v tag η)
def Frame.enclose : Frame α → Page α → Page α
  | .left r,l | .right l,r => link l r

structure Focus (α : Type*) where
  entry : Item α
  path : List (Frame α)

def Focus.real (v : α → β) (tag : Point → ℕ) (η : ℝ) (c : Focus α) : Directory.Focus β :=
  ⟨c.entry.real v tag η,c.path.map (Frame.real v tag η)⟩

/-- One time component is the specialized ordinary tree cost. The other,
carried by TimeM, includes the actual sparse sign evaluations. -/
def seek (exp : Point → ℕ) (x : Coord) : Page α → List (Frame α) → TimeM ℕ (Focus α × ℕ)
  | .tip e,fs => ⟨(⟨e,fs⟩,1),1⟩
  | .fork _ _ a b l r,fs =>
    let test := compare exp x (.separator a.atom b.atom)
    let z := if test.ret = .lt then seek exp x l (.left r::fs) else seek exp x r (.right l::fs)
    ⟨(z.ret.1,z.ret.2+2),z.time+test.time+2⟩

theorem is_lt {o : Ordering} {a b : ℝ} (h : HasSign o (a-b)) : (o=.lt ↔ a<b) := by
  cases o with
  | lt => simp [sub_neg.mp h]
  | eq => simp [sub_eq_zero.mp h]
  | gt => simp [not_lt.mpr (sub_pos.mp h).le]

theorem is_eq {o : Ordering} {a b : ℝ} (h : HasSign o (a-b)) : (o=.eq ↔ a=b) := by
  cases o with
  | lt => simp [(sub_neg.mp h).ne]
  | eq => simp [sub_eq_zero.mp h]
  | gt => simp [(sub_pos.mp h).ne']

theorem seek_real (tag : Point → ℕ) (x : Coord) (hb : x.Bounded 3) (d : Page α) (fs : List (Frame α)) :
    let z := seek (powers tag) x d fs
    z.time ≤ (budget 3+2)*z.ret.2 ∧
    ∀ᶠ η in PositiveLimit, ∀ (v : α → β),
      Directory.seek (x.value tag η) (real v tag η d) (fs.map (Frame.real v tag η)) =
        ⟨z.ret.1.real v tag η,z.ret.2⟩ := by
  induction d generalizing fs with
  | tip e => exact ⟨by change 1 ≤ (budget 3+2)*1; omega,Eventually.of_forall fun _ _ => rfl⟩
  | fork lo hi a b l r il ir =>
    let t := compare (powers tag) x (.separator a.atom b.atom)
    obtain ⟨tc,ts⟩ := compare_spec (a := x) (b := .separator a.atom b.atom) hb ⟨a.bound,b.bound⟩ tag
    change t.time ≤ budget 3 at tc
    by_cases left : t.ret = .lt
    · obtain ⟨cost,same⟩ := il (.left r::fs)
      simp only [seek,show (compare (powers tag) x (.separator a.atom b.atom)).ret = .lt from left,ite_true]
      refine ⟨by change _+t.time+2 ≤ _; nlinarith only [cost,tc,Nat.zero_le (budget 3)],?_⟩
      filter_upwards [ts,same] with η sign_eq eq v
      have lt := (is_lt sign_eq).mp left
      simpa only [real,Directory.seek,show x.value tag η < (a.value tag η+b.value tag η)/2 from lt,
        ite_true,List.map_cons,Frame.real] using congrArg (fun z : TimeM ℕ (Directory.Focus β) =>
          (⟨z.ret,z.time+2⟩ : TimeM ℕ _)) (eq v)
    · obtain ⟨cost,same⟩ := ir (.right l::fs)
      simp only [seek,show (compare (powers tag) x (.separator a.atom b.atom)).ret ≠ .lt from left,ite_false]
      refine ⟨by change _+t.time+2 ≤ _; nlinarith only [cost,tc,Nat.zero_le (budget 3)],?_⟩
      filter_upwards [ts,same] with η sign_eq eq v
      have lt := mt (is_lt sign_eq).mpr left
      simpa only [real,Directory.seek,show ¬ x.value tag η < (a.value tag η+b.value tag η)/2 from lt,
        ite_false,List.map_cons,Frame.real] using congrArg (fun z : TimeM ℕ (Directory.Focus β) =>
          (⟨z.ret,z.time+2⟩ : TimeM ℕ _)) (eq v)

def close : List (Frame α) → Page α → TimeM ℕ (Page α)
  | [],p => ⟨p,1⟩
  | f::fs,p => let z := close fs (f.enclose p); ⟨z.ret,z.time+5⟩

theorem close_real (v : α → β) (tag : Point → ℕ) (η : ℝ) (fs : List (Frame α)) (d : Page α) :
    Directory.close (fs.map (Frame.real v tag η)) (d.real v tag η) =
      ⟨(close fs d).ret.real v tag η,(close fs d).time⟩ := by
  have en (f : Frame α) (p : Page α) : (f.real v tag η).enclose (p.real v tag η) = (f.enclose p).real v tag η := by
    cases f <;> simp [Frame.enclose,Frame.real,Directory.Frame.enclose]
  induction fs generalizing d with
  | nil => rfl
  | cons a fs ih => simp [close,Directory.close,en,ih]

def collect : Page α → List (Item α) → TimeM ℕ (List (Item α))
  | .tip e,xs => ⟨e::xs,1⟩
  | .fork _ _ _ _ l r,xs => let b := collect r xs; let f := collect l b.ret; ⟨f.ret,f.time+b.time+1⟩

theorem collect_real (v : α → β) (tag : Point → ℕ) (η : ℝ) (d : Page α) (xs : List (Item α)) :
    Directory.collect (d.real v tag η) (xs.map (Item.real v tag η)) =
      ⟨(collect d xs).ret.map (Item.real v tag η),(collect d xs).time⟩ := by
  induction d generalizing xs with
  | tip => rfl
  | fork lo hi a b l r il ir => simp [real,Directory.collect,collect,il,ir]

end Page

structure Store (α : Type*) where
  arity : ℕ
  dir : Page α

namespace Store
variable {α β : Type*}

def real (v : α → β) (tag : Point → ℕ) (η : ℝ) (p : Store α) : BTree.Store β := ⟨p.arity,p.dir.real v tag η⟩

def pack (fallback : Item α) (xs : List (Item α)) (n : ℕ) : TimeM ℕ (Store α) :=
  let b := Page.build fallback xs
  ⟨⟨n,b.ret⟩,b.time+1⟩

theorem pack_real (v : α → β) (tag : Point → ℕ) (η : ℝ) (fallback : Item α) (xs : List (Item α)) (n : ℕ) :
    BTree.Store.pack (fallback.real v tag η) (xs.map (Item.real v tag η)) n =
      ⟨(pack fallback xs n).ret.real v tag η,(pack fallback xs n).time⟩ := by
  simp [pack,BTree.Store.pack,real,Page.build_real]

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

theorem repair_real (v : α → β) (tag : Point → ℕ) (η : ℝ) (g : ℕ) (s : Store α) (c : Page.Focus α)
    (z : Growth (Item α)) :
    BTree.Store.repair g (s.real v tag η) (c.real v tag η) (z.map (Item.real v tag η)) =
      ⟨(repair g s c z).ret.map (real v tag η),(repair g s c z).time⟩ := by
  cases z with
  | one a =>
    have done := Page.close_real v tag η c.path (.tip a)
    simp only [Page.real] at done
    simp [repair,BTree.Store.repair,real,Page.Focus.real,Growth.map,done]
  | two a b =>
    let ab := Page.link (.tip a) (.tip b)
    have done := Page.close_real v tag η c.path ab
    have all_ := Page.collect_real v tag η (Page.close c.path ab).ret []
    simp only [List.map_nil] at all_
    change Directory.close _ (Directory.link (.tip (a.real v tag η)) (.tip (b.real v tag η))) = _ at done
    simp only [repair,BTree.Store.repair,real,Page.Focus.real,Growth.map,done,all_,←List.map_take,←List.map_drop,pack_real]
    split <;> rfl

end Store
end DCH.IntervalTree.Sentinels.Symbolic
