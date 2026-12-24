module

public import DCH.IntervalTree.Sentinels
import Mathlib.Tactic

/-! Lowest common ancestor in the physical endpoint tree. The returned
record contains the two extreme keys of the named node. With permanent
sentinels these two keys enclose the entire chunk, including its
unbounded ends, independently of changes to adjacent search separators. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BTree
open Cslib.Algorithms.Lean Set

namespace Directory
variable {α : Type*}
def shared (a b : ℝ) : Directory α → TimeM ℕ (Option (Child α))
  | .tip e => ⟨some e,1⟩
  | .fork _ _ k l r =>
    if b < k then let z := shared a b l; ⟨z.ret,z.time+1⟩
    else if k < a then let z := shared a b r; ⟨z.ret,z.time+2⟩
    else ⟨none,2⟩

theorem shared_cost (p : Directory α) (a b : ℝ) : (p.shared a b).time ≤ 2*p.page.height+1 := by
  induction p with
  | tip => rfl
  | fork lo hi k l r il ir => simp only [shared,page,Page.height]; split_ifs <;> dsimp only <;> omega

theorem shared_lookup (p : Directory α) {a b : ℝ} (ord : a ≤ b) {c : Child α} (selected : (p.shared a b).ret = some c) :
    (p.page.lookup a).ret = c ∧ (p.page.lookup b).ret = c := by
  induction p with
  | tip => exact ⟨Option.some.inj selected,Option.some.inj selected⟩
  | fork _ _ k l r il ir =>
    by_cases left : b < k
    · simpa [page,Page.lookup,ord.trans_lt left,left] using il (by simpa [shared,left] using selected)
    · by_cases right : k < a
      · simpa [page,Page.lookup,right.not_gt,left] using ir (by simpa [shared,left,right] using selected)
      · simp [shared,left,right] at selected

theorem shared_canonical {ν : Type*} (p : Directory α) (a b : ℝ) (label : Child α → Route ν)
    (I : Range) (lo : I.lo = a) (hi : I.hi = b) :
    ((p.page.route label).layout.canonical I).ret =
      (p.shared a b).ret.bind (fun c => ((label c).layout.canonical I).ret) := by
  induction p with
  | tip => rfl
  | fork _ _ k l r il ir =>
    by_cases left : b < k
    · simp [shared,page,Page.route,Route.layout,Layout.canonical,hi,left,il]
    · by_cases right : k < a <;> simp [shared,page,Page.route,Route.layout,Layout.canonical,hi,lo,left,right,ir]
end Directory

namespace Cached
structure Home where
  name : NodeName
  first : ℝ
  last : ℝ

def self (h : ℕ) (t : Tree h) : Home := ⟨(h,(entry h t).lo),(entry h t).lo,(entry h t).hi⟩

def locate (a b : ℝ) : (h : ℕ) → Tree h → TimeM ℕ Home
  | 0,t => ⟨self 0 t,1⟩
  | h+1,t =>
    let u := Directory.shared a b t.dir
    match u.ret with
    | none => ⟨self (h+1) t,u.time+1⟩
    | some c => let s := locate a b h c.data; ⟨s.ret,u.time+s.time+1⟩

theorem lookup_member {h} (x : ℝ) (p : Page ℝ (Child (Tree h)))
    (wf : p.Divides Child.lo Child.hi) (g : ℕ) (ok : ∀ c ∈ p.entries, Good g c)
    (mem : x ∈ readKeys p.entries) : x ∈ keys h (p.lookup x).ret.data := by
  induction p with
  | tip => simpa [Page.entries,readKeys,Page.lookup] using mem
  | fork k l r il ir =>
    obtain ⟨below,above,lo,ro⟩ := wf
    have ol (c) (hc : c ∈ l.entries) := ok c (List.mem_append_left _ hc)
    have ore (c) (hc : c ∈ r.entries) := ok c (List.mem_append_right _ hc)
    obtain ⟨c,hc,hx⟩ := List.mem_flatMap.mp mem
    rcases List.mem_append.mp hc with left|right
    · have lt := ((good_extrema (ol c left)).bound x hx).2.trans_lt (below c left)
      simpa [Page.lookup,lt] using il lo ol (List.mem_flatMap.mpr ⟨c,left,hx⟩)
    · have ge := (above c right).trans_le ((good_extrema (ore c right)).bound x hx).1
      simpa [Page.lookup,ge.not_gt] using ir ro ore (List.mem_flatMap.mpr ⟨c,right,hx⟩)

/-- The contact range lives inside the hull of the endpoint leaves at
its chosen node. This is the span needed by saved witness certificates. -/
theorem locate_correct {g min h} (t : Tree h) (vt : Valid g min h t) (a b : ℝ) (ord : a ≤ b)
    (aStored : a ∈ keys h t) (bStored : b ∈ keys h t) :
    let z := locate a b h t
    let I : Range := ⟨a,b,EReal.coe_le_coe_iff.mpr ord⟩
    ((route h t).layout.canonical I).ret = some z.ret.name ∧
      z.ret.first ≤ a ∧ b ≤ z.ret.last ∧ z.time ≤ (h+1)*(2*Nat.clog 2 (2*g)+2) := by
  let I : Range := ⟨a,b,EReal.coe_le_coe_iff.mpr ord⟩
  induction h generalizing min with
  | zero =>
    have ex := extrema vt
    exact ⟨rfl,(ex.bound _ aStored).1,(ex.bound _ bStored).2,by change 1 ≤ 1*(2*_+2); omega⟩
  | succ h ih =>
    let z := t.dir.shared a b
    let children := fun (c : Child (Tree h)) => route h c.data
    have eq := Directory.shared_canonical t.dir a b children I rfl rfl
    have tc := (Directory.shared_cost t.dir a b).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 vt.1.shape) 1)
    change z.time ≤ _ at tc
    have cspan := extrema vt
    change ((Layout.slot (h+1,t.dir.low) (t.dir.page.route children).layout).canonical I).ret = _ ∧ _
    rw [Layout.canonical]
    simp only [TimeM.ret_bind,TimeM.ret_pure,eq]
    cases sel : z.ret with
    | none =>
      change (t.dir.shared a b).ret = none at sel
      simp only [locate,sel,Option.bind_none]
      refine ⟨rfl,(cspan.bound _ aStored).1,(cspan.bound _ bStored).2,?_⟩
      change z.time+1 ≤ ((h+1)+1)*(2*Nat.clog 2 (2*g)+2)
      exact (by omega : z.time+1 ≤ 2*Nat.clog 2 (2*g)+2).trans
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    | some c =>
      have both := Directory.shared_lookup t.dir ord sel
      have theChild : c ∈ t.entries := by
        change c ∈ t.dir.page.entries
        rw [←t.dir.page.position_eq a,←both.1,←t.dir.page.position_lookup]
        exact List.mem_append_right _ List.mem_cons_self
      have mem (x : ℝ) (inTree : x ∈ keys (h+1) t) (atChild : (t.dir.page.lookup x).ret = c) :
          x ∈ keys h c.data :=
        atChild ▸ lookup_member x t.dir.page (Directory.fields vt.1.fields).1 g vt.2 inTree
      obtain ⟨found,le,ge,time⟩ := ih c.data (vt.2 c theChild).2 (mem a aStored both.1) (mem b bStored both.2)
      change (((children c).layout.canonical I).ret) = _ at found
      change (t.dir.shared a b).ret = some c at sel
      simp only [Option.bind_some,found,Option.some_or,locate,sel]
      refine ⟨trivial,le,ge,?_⟩
      change z.time+_+1 ≤ ((h+1)+1)*_
      rw [Nat.add_one_mul]; omega

end Cached
end DCH.IntervalTree.BTree
