module

public import DCH.Splitter.TreeBound
import Mathlib.Tactic

/-! Recover the actual leaf from a successful protected search and apply the
balanced split at that leaf. The live layout includes its leaf payloads and
their marked parent paths. Rank keys are the zero-based ordinals of a leaf;
no random-access operation is used by the locating search. -/

@[expose] public section
namespace DCH.SplitterTree
open FingerTree ProtectedSearch
variable {ι β : Type*}

/-- On the current chain, each live leaf has its represented payload and zipper.
The ranked view gives the first and last ordinal covered by each node. -/
structure LiveLeaves (t : Links ι ℕ) (L : Layout t) (xs : List β) where
  size : L.n = xs.length
  low : ∀ u, t.low u = L.start u
  high : ∀ u, t.high u+1 = L.stop u
  fingers : Links.Fingers ι
  aligned : Links.Aligned t L fingers 0 0
  value : ∀ u, L.height u = 0 → β
  path : ∀ u, L.height u = 0 → Path β 0
  marks : ∀ u (h : L.height u = 0), Marked (path u h)
  rank : ∀ u h, (path u h).before.length = L.start u
  sequence : ∀ u h, (path u h).fill [value u h] = xs

structure Located {β : Type*} (xs : List β) (i : ℕ) where
  x : β
  path : Path β 0
  mark : Marked path
  work : ℕ
  rank : path.before.length+1 = i
  contents : path.fill [x] = xs
  bound : work ≤ 2*(min i (xs.length+1-i)).log2+4

/-- Search for the one-based pivot, returning a concrete marked leaf path. -/
def LiveLeaves.locate {t : Links ι ℕ} {L : Layout t} {xs : List β} (v : LiveLeaves t L xs)
    (i : ℕ) (hi : 0 < i ∧ i ≤ L.n) : Located xs i := by
  let y := i-1
  have real : y < L.n := by dsimp [y]; omega
  have key : L.Key y y := ⟨real,by intro u; rw [v.low],by intro u; have := v.high u; omega⟩
  let r := t.search y L.rootHeight v.fingers
  have ⟨hr,hh,hc⟩ := Links.search_bound t key v.aligned
  change L.start r.1 = y at hr
  change L.height r.1 = 0 at hh
  change r.2 ≤ 2*(Links.distance L.n 0 y).log2+4 at hc
  have dist : Links.distance L.n 0 y ≤ min i (xs.length+1-i) := by
    simp only [Links.distance,Nat.dist_zero_left]
    dsimp [y]
    have := v.size
    omega
  refine ⟨v.value r.1 hh,v.path r.1 hh,v.marks r.1 hh,r.2,?_,v.sequence r.1 hh,?_⟩
  · rw [v.rank,hr]; dsimp [y]; omega
  · have := log2_mono_of_le dist
    omega

structure PivotResult (β : Type*) where
  left : Cursor β
  right : Cursor β
  pivot : β
  visits : ℕ

/-- Complete the protected answer without a supplied pivot finger. -/
def LiveLeaves.applySplit {t : Links ι ℕ} {L : Layout t} {xs : List β} (v : LiveLeaves t L xs)
    (i : ℕ) (hi : 0 < i ∧ i ≤ L.n) : PivotResult β :=
  let f := v.locate i hi
  let r := (fingerSplit f.path f.mark f.x).val
  ⟨r.1,r.2.1,f.x,f.work+r.2.2⟩

theorem LiveLeaves.applySplit_spec {t : Links ι ℕ} {L : Layout t} {xs : List β}
    (v : LiveLeaves t L xs) (i : ℕ) (hi : 0 < i ∧ i ≤ L.n) :
    let r := v.applySplit i hi
    r.left.items = xs.take i ∧ r.right.items = xs.drop (i-1) ∧
      r.left.items.getLast? = some r.pivot ∧ r.right.items.head? = some r.pivot := by
  let f := v.locate i hi
  let cut := (fingerSplit f.path f.mark f.x).val
  obtain ⟨hl,hr,_⟩ := (fingerSplit f.path f.mark f.x).property
  change cut.1.items = _ at hl
  change cut.2.1.items = _ at hr
  have hx := f.contents
  rw [f.path.fill_eq,List.append_assoc,List.singleton_append] at hx
  have hleft : xs.take i = f.path.before++[f.x] := by
    apply (congrArg (List.take i) hx.symm).trans
    apply (congrArg (fun j => (f.path.before++f.x::f.path.after).take j) f.rank.symm).trans
    rw [List.take_succ_eq_append_getElem (by simp)]
    simp
  have hright : xs.drop (i-1) = f.x :: f.path.after := by
    apply (congrArg (List.drop (i-1)) hx.symm).trans
    have eq : i-1 = f.path.before.length := by have := f.rank; omega
    rw [eq,List.drop_left]
  change cut.1.items = _ ∧ cut.2.1.items = _ ∧ cut.1.items.getLast? = some f.x ∧ cut.2.1.items.head? = some f.x
  exact ⟨hl.trans hleft.symm,hr.trans hright.symm,by simp [hl],by simp [hr]⟩

def locatedCredit (n : ℕ) := 7*SplitArray.potential n

/-- The extra rank-to-leaf search is included in the same constant amortized
charge. The queried chain supplies all zipper and payload information. -/
theorem LiveLeaves.complete {t : Links ι ℕ} {L : Layout t} {xs : List β} (v : LiveLeaves t L xs)
    {c d e : ProtectedColoring L.n} {initial : State c} {s : State d} {calls rounds}
    (hist : Pending initial s calls rounds) (hm : d.Shrinks e) {i : ℕ} {ok : e.Uncolored i}
    (found : (run (s.shrinks hm)).reply = Reply.found i ok) :
    let f := v.locate i ok.real
    let z := v.applySplit i ok.real
    rounds+(run (s.shrinks hm)).rounds+z.visits+z.left.credit+z.right.credit+
      locatedCredit z.left.items.length+locatedCredit z.right.items.length ≤
        f.path.credit+locatedCredit xs.length+calls+90 := by
  let f := v.locate i ok.real
  let z := (fingerSplit f.path f.mark f.x).val
  let a := f.path.before.length+1
  let b := f.path.after.length+1
  have hi : i = a := f.rank.symm
  have hseq := congrArg List.length f.contents
  rw [f.path.fill_eq] at hseq
  simp only [List.length_append,List.length_cons,List.length_nil] at hseq
  have size := v.size
  have old : L.n = f.path.before.length+1+f.path.after.length := by omega
  have hh := complete_split_charge hist hm found f.path f.mark f.x hi old
  obtain ⟨hl,hr,_⟩ := (fingerSplit f.path f.mark f.x).property
  change z.1.items = _ at hl
  change z.2.1.items = _ at hr
  have al : z.1.items.length = a := by simp [hl,a]
  have bl : z.2.1.items.length = b := by simp [hr,b]
  have hmin : min i (xs.length+1-i) = min a b := by
    rw [hi]; congr 1; dsimp [a,b]; omega
  have hloc := f.bound
  rw [hmin] at hloc
  have hp := SplitArray.split_credit a b
  have he : a+b = xs.length+1 := by dsimp [a,b]; omega
  rw [he] at hp
  have inc := sizeCredit_extend xs.length
  dsimp [sizeCredit] at inc
  change rounds+(run (s.shrinks hm)).rounds+z.2.2+z.1.credit+z.2.1.credit+
    splitterCredit z.1.items.length+splitterCredit z.2.1.items.length ≤
    f.path.credit+splitterCredit L.n+calls+80 at hh
  change rounds+(run (s.shrinks hm)).rounds+(f.work+z.2.2)+z.1.credit+z.2.1.credit+
    locatedCredit z.1.items.length+locatedCredit z.2.1.items.length ≤ f.path.credit+locatedCredit xs.length+calls+90
  rw [al,bl,size] at hh
  rw [al,bl]
  dsimp [locatedCredit,splitterCredit] at *
  omega

end DCH.SplitterTree
