module

public import DCH.IntervalTree.SymbolicExtent
public import DCH.IntervalTree.SpanTest
import Mathlib.Tactic

/-! Physical comparisons for locating a chunk, redirecting its canonical
list at a split and testing an old owner's extent. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic
open Perturb Cslib.Algorithms.Lean BTree Filter
open scoped Classical

def Leaf.raw (l : Leaf) (tag : Point → ℕ) (η : ℝ) : EReal :=
  match l with
  | .zero => 0
  | .bottom => ⊥
  | .top => ⊤
  | .crossing e => e.value tag η

@[simp] theorem Leaf.encode_raw (l : Leaf) (tag : Point → ℕ) (η : ℝ) :
    encode (l.raw tag η) = l.value tag η := by
  cases l <;> simp [raw,value,atom,Symbolic.crossing,Atom.value,HistoricalKey.Edge.form_value,Sentinels.finite]
  change finite 0 = 0
  norm_num [finite]

inductive Side | left | right | middle deriving DecidableEq

def side (exp : Point → ℕ) (lo hi l r : Leaf) : TimeM ℕ (Side × ℕ) :=
  let sep := Coord.separator l.atom r.atom
  let left := compare exp (.key hi.atom) sep
  if left.ret=.lt then ⟨(.left,1),left.time+1⟩
  else
    let right := compare exp sep (.key lo.atom)
    ⟨(if right.ret=.lt then .right else .middle,2),left.time+right.time+2⟩

def sideReal (lo hi cut : ℝ) : Side × ℕ :=
  if hi<cut then (.left,1) else (if cut<lo then .right else .middle,2)

theorem side_real (tag : Point → ℕ) (lo hi a b : Leaf) :
    let z := side (powers tag) lo hi a b
    z.time ≤ (budget 3+2)*z.ret.2 ∧
    ∀ᶠ η in PositiveLimit, sideReal (lo.value tag η) (hi.value tag η) ((a.value tag η+b.value tag η)/2) = z.ret := by
  let c := Coord.separator a.atom b.atom
  let l := compare (powers tag) (.key hi.atom) c
  let r := compare (powers tag) c (.key lo.atom)
  have cb : c.Bounded 3 := ⟨a.bound,b.bound⟩
  obtain ⟨ltm,lsp⟩ := compare_spec (a:=.key hi.atom) (b:=c) hi.bound cb tag
  obtain ⟨rtm,rsp⟩ := compare_spec (a:=c) (b:=.key lo.atom) cb lo.bound tag
  change l.time ≤ budget 3 at ltm; change r.time ≤ budget 3 at rtm
  by_cases left : l.ret=.lt
  · have shape : side (powers tag) lo hi a b = ⟨(.left,1),l.time+1⟩ := ite_eq_left left
    rw [shape]; refine ⟨by dsimp; omega,?_⟩
    filter_upwards [lsp] with η hs
    exact ite_eq_left ((Page.is_lt hs).mp left)
  · have shape : side (powers tag) lo hi a b = ⟨((if r.ret=.lt then .right else .middle),2),l.time+r.time+2⟩ := ite_eq_right left
    rw [shape]; refine ⟨by dsimp; omega,?_⟩
    filter_upwards [lsp,rsp] with η ls rs
    have hl := mt (Page.is_lt ls).mpr left
    have hr := Page.is_lt rs
    change (r.ret=.lt ↔ (a.value tag η+b.value tag η)/2 < lo.value tag η) at hr
    change ¬hi.value tag η < (a.value tag η+b.value tag η)/2 at hl
    simp [sideReal,hl,hr]

def Event.dest (exp : Point → ℕ) (e : Event) (lo hi : Leaf) : TimeM ℕ ℕ :=
  let z := side exp lo hi e.leftHigh e.rightLow
  ⟨match z.ret.1 with | .left => e.old | .right => e.sibling | .middle => e.parent,z.time+1⟩

theorem Event.dest_real (tag : Point → ℕ) (e : Event) (lo hi : Leaf) :
    let z := e.dest (powers tag) lo hi
    z.time ≤ 2*(budget 3+2)+1 ∧
    ∀ᶠ η in PositiveLimit, (e.real tag η).dest (lo.value tag η) (hi.value tag η) = z.ret := by
  let b := side (powers tag) lo hi e.leftHigh e.rightLow
  obtain ⟨time,same⟩ := side_real tag lo hi e.leftHigh e.rightLow
  change b.time ≤ (budget 3+2)*b.ret.2 at time
  have len : b.ret.2≤2 := by simp [b,side]; split <;> simp
  have cap := Nat.mul_le_mul_left (budget 3+2) len
  refine ⟨by change b.time+1 ≤ _; nlinarith only [time,cap],?_⟩
  filter_upwards [same] with η hs
  change (if _ then e.old else if _ then e.sibling else e.parent) =
    match b.ret.1 with | .left => e.old | .right => e.sibling | .middle => e.parent
  change sideReal _ _ _=b.ret at hs; rw [←hs]
  simp only [Event.real,sideReal]
  by_cases l : hi.value tag η < (e.leftHigh.value tag η + e.rightLow.value tag η) / 2 <;>
    by_cases r : (e.leftHigh.value tag η + e.rightLow.value tag η) / 2 < lo.value tag η <;> simp [l,r]

def Site.fits (exp : Point → ℕ) (s : Site) (lo hi : Leaf) : TimeM ℕ Bool :=
  let l := compare exp (.key lo.atom) (.key s.lo.atom)
  let r := compare exp (.key s.hi.atom) (.key hi.atom)
  ⟨decide (l.ret≠.lt ∧ r.ret≠.lt),l.time+r.time+2⟩

theorem Site.fits_real (tag : Point → ℕ) (s : Site) (lo hi : Leaf) :
    let z := s.fits (powers tag) lo hi
    z.time ≤ 2*budget 3+2 ∧
    ∀ᶠ η in PositiveLimit, z.ret = decide (Sentinels.fits (s.real tag η) (lo.raw tag η) (hi.raw tag η)) := by
  obtain ⟨ltm,lsp⟩ := compare_spec (a:=.key lo.atom) (b:=.key s.lo.atom) (d:=3) lo.bound s.lo.bound tag
  obtain ⟨rtm,rsp⟩ := compare_spec (a:=.key s.hi.atom) (b:=.key hi.atom) (d:=3) s.hi.bound hi.bound tag
  refine ⟨by change _+_+2≤_; omega,?_⟩
  filter_upwards [lsp,rsp] with η lhs rhs
  apply Bool.eq_iff_iff.mpr
  simp only [Site.fits,Sentinels.fits,Site.real,Leaf.encode_raw,decide_eq_true_eq]
  exact and_congr ((Page.is_lt lhs).not.trans not_lt) ((Page.is_lt rhs).not.trans not_lt)

namespace Page
variable {α β : Type*}

def shared (exp : Point → ℕ) (lo hi : Leaf) : Page α → TimeM ℕ (Option (Item α) × ℕ)
  | .tip e => ⟨(some e,1),1⟩
  | .fork _ _ a b l r =>
    let s := side exp lo hi a b
    let next := match s.ret.1 with | .left => shared exp lo hi l | .right => shared exp lo hi r | .middle => ⟨(none,0),0⟩
    ⟨(next.ret.1,next.ret.2+s.ret.2),next.time+s.time⟩

theorem shared_real (tag : Point→ℕ) (lo hi : Leaf) (p : Page α) :
    let z := shared (powers tag) lo hi p
    z.time ≤ (budget 3+2)*z.ret.2 ∧ ∀ᶠ η in PositiveLimit, ∀ (v : α → β),
      Directory.shared (lo.value tag η) (hi.value tag η) (p.real v tag η) =
      ⟨z.ret.1.map (Item.real v tag η),z.ret.2⟩ := by
  induction p with
  | tip => exact ⟨by change 1≤(budget 3+2)*1; omega,Eventually.of_forall fun _ _ => rfl⟩
  | fork l h a b p q il ir =>
    let s := side (powers tag) lo hi a b
    obtain ⟨sc,ss⟩ := side_real tag lo hi a b
    obtain ⟨lc,ls⟩ := il; obtain ⟨rc,rs⟩ := ir
    change s.time ≤ (budget 3+2)*s.ret.2 at sc
    constructor
    · simp only [shared,show side (powers tag) lo hi a b=s from rfl]
      cases s.ret.1 <;> dsimp only <;> rw [Nat.mul_add] <;> omega
    filter_upwards [ls,rs,ss] with η left right same f
    change sideReal _ _ _=s.ret at same
    simp only [Page.real,Directory.shared,shared,show side (powers tag) lo hi a b=s from rfl,←same]
    unfold sideReal
    split_ifs <;> simp_all

end Page

def locate (exp : Point → ℕ) (lo hi : Leaf) : (h : ℕ) → Tree h → TimeM ℕ (Site × ℕ)
  | 0,t => ⟨(self 0 t,1),1⟩
  | h+1,t =>
    let s := Page.shared exp lo hi t.2.dir
    let next := match s.ret.1 with
      | none => (⟨(self (h+1) t,0),0⟩ : TimeM ℕ _)
      | some c => locate exp lo hi h c.data
    ⟨(next.ret.1,s.ret.2+next.ret.2+1),s.time+next.time+1⟩

theorem locate_real (tag : Point → ℕ) (lo hi : Leaf) (h : ℕ) (t : Tree h) :
    let z := locate (powers tag) lo hi h t
    z.time ≤ (budget 3+2)*z.ret.2 ∧ ∀ᶠ η in PositiveLimit,
      Addressed.locate (lo.value tag η) (hi.value tag η) h (realTree tag η h t) =
      ⟨z.ret.1.real tag η,z.ret.2⟩ := by
  induction h with
  | zero => exact ⟨by change 1≤(budget 3+2)*1; omega,Eventually.of_forall fun _ => rfl⟩
  | succ h ih =>
    let s := Page.shared (powers tag) lo hi t.2.dir
    obtain ⟨price,same⟩ := Page.shared_real (β:=Addressed.Tree h) tag lo hi t.2.dir
    change s.time≤(budget 3+2)*s.ret.2 at price
    cases eq : s.ret.1 with
    | none =>
      constructor
      · simp only [locate,show Page.shared (powers tag) lo hi t.2.dir=s from rfl,eq,Nat.add_zero,Nat.mul_add,Nat.mul_one]
        omega
      filter_upwards [same] with η ss
      have e := ss (realTree tag η h)
      change Directory.shared _ _ _ = ⟨s.ret.1.map _,s.ret.2⟩ at e
      simp only [Addressed.locate,realTree,Store.real,e,locate,show Page.shared (powers tag) lo hi t.2.dir=s from rfl,
        eq,Option.map_none,Nat.add_zero,self_real]
    | some c =>
      obtain ⟨cost,sub⟩ := ih c.data
      constructor
      · simp only [locate,show Page.shared (powers tag) lo hi t.2.dir=s from rfl,eq,Nat.mul_add,Nat.mul_one]
        omega
      filter_upwards [same,sub] with η ss hc
      have e := ss (realTree tag η h)
      change Directory.shared _ _ _ = ⟨s.ret.1.map _,s.ret.2⟩ at e
      simp only [Addressed.locate,realTree,Store.real,e,locate,show Page.shared (powers tag) lo hi t.2.dir=s from rfl,
        eq,Option.map_some,Item.real,hc]

end DCH.IntervalTree.Sentinels.Symbolic
