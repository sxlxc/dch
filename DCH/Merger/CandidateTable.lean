module

public import DCH.Merger.PayloadSelection
public import DCH.Merger.SpliceClipArray
import Mathlib.Tactic

/-! A shared backing for all inner splitter handles. A pair of absolute
vertical ranks carves out exactly the eligible inclusive columns. The two
incident slopes in every payload are calculated once from the source chain. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set OracleArray Overlay
open scoped Classical
variable {S : Finset Point}

theorem upper_records (S : Finset Point) : ∀ n ∈ records none (UpperChain S), n.Valid S := by
  let V := vertexFinset S
  have veq : (V : Set Point)=upperVertices S := by ext; simp [V]
  have geom : upperVertices V=upperVertices S := by unfold upperVertices; rw [veq]; exact congrArg _ (upperClosure_upperVertices S)
  have base : BaseChain V (UpperChain S) :=
    ⟨upperChain_increasing _,fun q => geom.symm ▸ mem_upperChain,fun q => by simp [V]⟩
  intro n hn
  obtain ⟨vert,left,right⟩ := records_valid base n hn
  exact ⟨geom ▸ vert,geom ▸ left,geom ▸ right⟩

structure CandidateTable (S : Finset Point) where
  data : Array (SiteInput S)
  points : data.toList.map SiteInput.p = UpperChain S

namespace CandidateTable
local notation "L" => UpperChain S

def build (S : Finset Point) : CandidateTable S :=
  ⟨((records none (UpperChain S)).pmap Neighbors.siteInput (upper_records S)).toArray,by
    simp only [List.map_pmap,Neighbors.siteInput,List.pmap_eq_map,records_points]⟩

theorem size (s : CandidateTable S) : s.data.size=(UpperChain S).length := by simpa using congrArg List.length s.points

theorem point (s : CandidateTable S) (i : ℕ) (hi : i<s.data.size) :
    s.data[i].p=L[i]'(by simpa [←s.size] using hi) := by
  have a := congrArg (fun A => A[i]?) s.points
  simpa [List.getElem?_eq_getElem (s.size ▸ hi : i<(UpperChain S).length),Array.getElem?_eq_getElem hi] using a

noncomputable def slice (s : CandidateTable S) (l r : ℕ) (le : l≤r) (bound : r≤s.data.size) :
    Slice (SiteInput S) := ⟨s.data,l,r,le,bound⟩

theorem slice_member (s : CandidateTable S) (l r : ℕ) (le : l≤r) (bound : r≤s.data.size) (v : SiteInput S) :
    v ∈ (s.slice l r le bound).items ↔ ∃ (i : ℕ) (hi : i<s.data.size), l ≤ i ∧ i < r ∧ s.data[i]=v := by
  constructor
  · intro mem
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp mem
    have b : j < r-l := by simpa [slice,Slice.size] using hj
    exact ⟨l+j,by omega,by omega,by omega,by rwa [Slice.atIndex _ _ (by simpa using hj)] at eq⟩
  · rintro ⟨i,hi,lo,up,rfl⟩
    apply List.mem_iff_getElem.mpr
    have j : i-l < (s.slice l r le bound).size := by change i-l<r-l; omega
    refine ⟨i-l,by simpa using j,?_⟩
    rw [Slice.atIndex _ _ j]
    simp [Slice.get,slice,Nat.add_sub_of_le lo]

def firstInclusive (a : ColumnArray L) (j : ℕ) (x : ℝ) : ℕ :=
  if h : 0<j ∧ j≤a.points.size then
    if (a.points[j-1]'(by omega)).1=x then j-1 else j
  else j

theorem firstInclusive_before (a : ColumnArray L) {x : ℝ} (ok : a.Valid x) (i : ℕ) (hi : i<(UpperChain S).length) :
    L[i].1 < x ↔ i < firstInclusive a (a.index x) x := by
  let j := a.index x
  have h := a.before_after ok i hi
  have up : j ≤ (UpperChain S).length := by
    have lim := (a.index_bounds x).2.trans a.keys.bounded
    simpa [j,a.keys_eq] using lim
  change L[i].1 ≤ x ↔ i<j at h
  unfold firstInclusive
  split
  next valid =>
    have pred : j-1 < (UpperChain S).length := by change 0<j ∧ j ≤ _ at valid; omega
    have ord := upperChain_increasing S
    have y := a.before_after ok (j-1) pred
    have py : L[j-1].1 ≤ x := y.mpr (by change j-1<j; omega)
    split
    next same =>
      have key : L[j-1].1=x := by simpa [j,a.points_eq] using same
      constructor
      · intro lt
        have cmp := h.mp lt.le
        by_contra! wrong
        have eq : i=j-1 := by omega
        exact lt.ne ((congrArg (fun z : Fin (UpperChain S).length => (L[z.val]).1) (show (⟨i,hi⟩ : Fin _) = ⟨j-1,pred⟩ from Fin.ext eq)).trans key)
      · intro lt
        exact (ord.rel_getElem_of_lt hi pred lt).trans_eq key
    next diff =>
      have key : L[j-1].1 ≠ x := by simpa [j,a.points_eq] using diff
      refine ⟨fun lt => h.mp lt.le,fun lt => ?_⟩
      rcases lt_or_eq_of_le (by omega : i≤j-1) with lt|eq
      · exact (ord.rel_getElem_of_lt hi pred lt).trans_le py
      · have t : L[i].1=L[j-1].1 := by subst i; rfl
        exact t.trans_lt (lt_of_le_of_ne py key)
  next invalid =>
    have zero : j=0 := by
      change ¬(0<j ∧ j≤a.points.size) at invalid
      rw [a.points_eq] at invalid
      simp only [List.size_toArray] at invalid
      omega
    exact ⟨fun lt => h.mp lt.le,fun lt => by omega⟩

structure Interval (S : Finset Point) where
  handle : Slice (SiteInput S)
  rest : ColumnArray (UpperChain S)
  work : ℕ

def interval (t : CandidateTable S) (a : ColumnArray L) (p q : Point)
    : Interval S := by
  let l := a.align p.1
  let r := l.2.1.align q.1
  let i := firstInclusive a l.1.keys.past p.1
  let j := r.1.keys.past
  have cut : l.1.keys.past=a.index p.1 := rfl
  have il : i≤a.index p.1 := by dsimp only [i,firstInclusive]; split <;> first | split <;> omega | omega
  have bound : j≤t.data.size := by
    have size := (l.2.1.index_bounds q.1).2.trans l.2.1.keys.bounded
    change l.2.1.index q.1 ≤ t.data.size
    rw [l.2.1.keys_eq] at size
    simpa [t.size] using size
  have next : a.index p.1 ≤ j := (l.2.1.index_bounds q.1).1
  exact ⟨t.slice i j (il.trans next) bound,r.2.1,l.2.2.2+r.2.2.2+1⟩

theorem interval_correct (t : CandidateTable S) (a : ColumnArray L) (p q : Point)
    (width : p.1≤q.1) (v₁ : a.Valid p.1) (v₂ : a.Valid q.1) :
    SliceRows p q (t.interval a p q).handle := by
  let a' := a.right p.1
  let i := firstInclusive a (a.index p.1) p.1
  let j := a'.index q.1
  have vr : a'.Valid q.1 := a.valid_right v₁ v₂ width
  have li (k) (hk : k<(UpperChain S).length) : i≤k ↔ p.1≤L[k].1 := by
    simpa only [not_lt] using (not_congr (firstInclusive_before a v₁ k hk)).symm
  have rj (k) (hk : k<(UpperChain S).length) : k<j ↔ L[k].1≤q.1 := (a'.before_after vr k hk).symm
  let s := (t.interval a p q).handle
  have le : i≤j := s.order
  have bd : j≤t.data.size := s.bound
  have view : s=t.slice i j le bd := rfl
  change SliceRows p q s
  rw [view]
  refine ⟨?_,?_,?_⟩
  · rw [List.pairwise_iff_getElem]
    intro b c hb hc lt
    have ib : i+b<t.data.size := by
      have h : b<j-i := by simpa [slice,Slice.size] using hb
      omega
    have ic : i+c<t.data.size := by
      have h : c<j-i := by simpa [slice,Slice.size] using hc
      omega
    rw [Slice.atIndex _ b (by simpa using hb),Slice.atIndex _ c (by simpa using hc)]
    change t.data[i+b].p.1<t.data[i+c].p.1
    rw [t.point _ ib,t.point _ ic]
    exact (upperChain_increasing S).rel_getElem_of_lt _ _ (by omega)
  · intro z hz
    obtain ⟨k,hk,lo,hi,rfl⟩ := (t.slice_member i j le bd z).mp hz
    rw [t.point k hk]
    exact ⟨(li k _).mp lo,(rj k _).mp hi⟩
  · intro z hz range
    obtain ⟨k,hk,eq⟩ := List.mem_iff_getElem.mp (mem_upperChain.mpr hz)
    have pos : k<t.data.size := t.size ▸ hk
    refine ⟨t.data[k],(t.slice_member i j le bd _).mpr ⟨k,pos,(li k hk).mpr (eq ▸ range.1),(rj k hk).mpr (eq ▸ range.2),rfl⟩,
      (t.point _ pos).trans eq⟩

theorem interval_cost (t : CandidateTable S) (a : ColumnArray L) (p q : Point) :
    let s := t.interval a p q
    s.work + SplitArray.potential s.rest.keys.size ≤ SplitArray.potential a.keys.size+23 := by
  have h := splitArrayBound a.keys p.1
  have k := splitArrayBound (a.right p.1).keys q.1
  change (a.keys.search p.1).2 + SplitArray.potential (a.left p.1).keys.size + SplitArray.potential (a.right p.1).keys.size ≤ _ at h
  change ((a.right p.1).keys.search q.1).2 + SplitArray.potential ((a.right p.1).left q.1).keys.size +
    SplitArray.potential ((a.right p.1).right q.1).keys.size ≤ _ at k
  change (a.keys.search p.1).2 + 3 + (((a.right p.1).keys.search q.1).2 + 3)+1 +
    SplitArray.potential ((a.right p.1).right q.1).keys.size ≤ _
  omega

theorem interval_rest (t : CandidateTable S) (a : ColumnArray L) (p q : Point) (ord : p.1≤q.1)
    (lo : a.Valid p.1) (hi : a.Valid q.1) {x} (valid : a.Valid x) (after : q.1≤x) : (t.interval a p q).rest.Valid x :=
  (a.right p.1).valid_right (a.valid_right lo hi ord) (a.valid_right lo valid (ord.trans after)) after

end CandidateTable
end DCH.Merger
