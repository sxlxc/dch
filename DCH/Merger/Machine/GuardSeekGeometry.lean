module

public import DCH.Merger.Machine.GuardSeek
import Mathlib.Tactic

/-! Tie the machine's first marked row to the geometric directional guard
and bound the number of rows visited using the previous aggressive spacing. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.GuardSeek
open Set Overlay GuardIndex
open scoped Classical
variable {S V : Finset Point} {G : Finset Shortcut}
local notation "C" => PointCertificate S V G
local notation "E" => EdgeEquality S V G
local notation "End" => SiteEnd S V G
local notation "R" => Row S V G

structure Indexed (d : Bool) (Q : Finset C) (X : Finset E) (xs : List R) (x : ℝ) : Prop where
  sorted : xs.Pairwise (fun a b => key d b.column < key d a.column)
  within : ∀ r∈xs, key d r.column ≤ key d x
  columns : ∀ r∈xs, (∃ v∈UpperChain (discretize V G), v.1=r.column) ∨ ∃ m∈fields Q X, m.1=r.column
  handles : ∀ r∈xs, ∀ p, r.guard=some p → p∈ends Q X ∧ (face d p).1=r.column
  covers : ∀ p∈ends Q X, key d (face d p).1 ≤ key d x →
    ∃ r∈xs, r.column=(face d p).1 ∧ r.guard.isSome

theorem first_row (xs : List R) (some_ : ∃ r∈xs, r.guard.isSome) :
    ∃ r rest p, xs=skips xs ++ r::rest ∧ found xs=some r ∧ r.guard=some p ∧
      ∀ a∈skips xs, a.guard=none := by
  induction xs with
  | nil => simp at some_
  | cons a xs ih =>
    cases mark : a.guard with
    | some p => exact ⟨a,xs,p,by simp [skips,mark],by simp [found,mark],mark,by simp [skips,mark]⟩
    | none =>
      obtain ⟨r,mem,yes⟩ := some_
      have tail : r∈xs := (List.mem_cons.mp mem).resolve_left (fun eq => by simp [eq,mark] at yes)
      obtain ⟨q,ys,p,split_,hit,guard_,miss⟩ := ih ⟨r,tail,yes⟩
      refine ⟨q,ys,p,by simpa [skips,mark] using congrArg (a::·) split_,by simpa [found,mark] using hit,guard_,?_⟩
      intro z hz
      rcases List.mem_cons.mp (by simpa [skips,mark] using hz) with rfl|past
      · exact mark
      · exact miss z past

theorem located {d : Bool} {Q : Finset C} {X : Finset E} {xs : List R} {x : ℝ} (index : Indexed d Q X xs x)
    (exists_ : ∃ p∈ends Q X, key d (face d p).1 ≤ key d x) :
    ∃ r p, found xs=some r ∧ r.guard=some p ∧ (face d p).1=r.column ∧ Nearest d Q X p x ∧
      ∀ a∈skips xs, a∈xs ∧ key d r.column<key d a.column := by
  obtain ⟨z,hz,eligible⟩ := exists_
  obtain ⟨a,ha,_,marked⟩ := index.covers z hz eligible
  obtain ⟨r,rest,p,split_,hit,guard_,miss⟩ := first_row xs ⟨a,ha,marked⟩
  have order_ := index.sorted
  rw [split_,List.pairwise_append] at order_
  have member : r∈xs := split_ ▸ List.mem_append_right _ List.mem_cons_self
  obtain ⟨hp,hcol⟩ := index.handles r member p guard_
  refine ⟨r,p,hit,guard_,hcol,⟨hp,hcol ▸ index.within r member,?_⟩,?_⟩
  · intro q hq elig
    obtain ⟨b,mem,col,mark⟩ := index.covers q hq elig
    rcases List.mem_append.mp (split_ ▸ mem) with before|after_
    · simp [miss b before] at mark
    · rcases List.mem_cons.mp after_ with rfl|later
      · rw [←col,hcol]
      · rw [←col,hcol]
        exact ((List.pairwise_cons.mp order_.2.1).1 b later).le
  · intro b hb
    exact ⟨split_ ▸ List.mem_append_left _ hb,order_.2.2 b hb r List.mem_cons_self⟩

def wingMarkers (d : Bool) (F : Finset Point) (u x : ℝ) := F.filter (fun z => key d z.1∈Ioo (key d u) (key d x))

def wingVertices (d : Bool) (u x : ℝ) (L : List Point) := L.filter (fun z => decide (key d z.1∈Ioo (key d u) (key d x)))

theorem wing_count_on {A : Set ℝ} (d : Bool) {Q : Finset C} {X : Finset E} {p : End} {x : ℝ}
    (near : Nearest d Q X p x) (apart : (Q : Set C).PairwiseDisjoint PointCertificate.interval)
    (spacing : SpliceView.SpacedOn V G (fields Q X) A)
    (region : ∀ z, key d z∈Ioo (key d p.point.1) (key d x) → z∈A)
    (bound : ∃ z∈fields Q X, key d x ≤ key d z.1) :
    (wingVertices d p.point.1 x (UpperChain (discretize V G))).length≤19 := by
  have nm := nearest_three d near apart
  obtain ⟨z,member,le⟩ := bound
  obtain ⟨low,hi⟩ := brackets near.1
  cases d with
  | false =>
    have n := SpliceView.density_columns_on spacing p.point.1 x region low ⟨z,member,le⟩
    simp only [key,Bool.false_eq_true,↓reduceIte] at nm
    simpa only [wingVertices,openColumns,List.countP_eq_length_filter,key,Bool.false_eq_true,↓reduceIte] using
      (show openColumns (UpperChain (discretize V G)) p.point.1 x≤19 from by unfold SpliceView.markerCount at n; omega)
  | true =>
    simp only [key,↓reduceIte,neg_le_neg_iff] at le
    have n := SpliceView.density_columns_on spacing x p.point.1 (fun z hz => region z ⟨neg_lt_neg hz.2,neg_lt_neg hz.1⟩) ⟨z,member,le⟩ hi
    simp only [key,↓reduceIte,mem_Ioo,neg_lt_neg_iff,and_comm] at nm
    have k : openColumns (UpperChain (discretize V G)) x p.point.1≤19 := by
      simp only [SpliceView.markerCount,mem_Ioo] at n
      omega
    simpa only [wingVertices,openColumns,List.countP_eq_length_filter,key,↓reduceIte,mem_Ioo,neg_lt_neg_iff,and_comm] using k

theorem skip_bound_on {A : Set ℝ} {d : Bool} {Q : Finset C} {X : Finset E} {xs : List R} {x : ℝ} (index : Indexed d Q X xs x)
    (exists_ : ∃ p∈ends Q X, key d (face d p).1 ≤ key d x)
    (apart : (Q : Set C).PairwiseDisjoint PointCertificate.interval) (spacing : SpliceView.SpacedOn V G (fields Q X) A)
    (region : ∀ p, Nearest d Q X p x → ∀ z, key d z∈Ioo (key d p.point.1) (key d x) → z∈A)
    (bound : ∃ z∈fields Q X, key d x ≤ key d z.1) : (skips xs).length≤23 := by
  obtain ⟨r,p,hit,mark,col,near,earlier⟩ := located index exists_
  let T := wingVertices d p.point.1 x (UpperChain (discretize V G))
  let M := wingMarkers d (fields Q X) p.point.1 x
  let cols := (skips xs).map Row.column
  have sub : cols.toFinset ⊆ {x} ∪ T.toFinset.image Prod.fst ∪ M.image Prod.fst := by
    intro v hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    obtain ⟨member,lt⟩ := earlier a ha
    have hi := index.within a member
    by_cases eq : a.column=x
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton.mpr eq))
    have inside : key d a.column∈Ioo (key d p.point.1) (key d x) :=
      ⟨(owner_before d p).trans_lt (col ▸ lt),lt_of_le_of_ne hi (fun same => eq (key_inj d same))⟩
    rcases index.columns a member with ⟨v,hv,colv⟩|⟨v,hv,colv⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v,List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hv,by simpa only [decide_eq_true_eq,colv] using inside⟩),colv⟩))
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨hv,colv ▸ inside⟩,colv⟩)
  obtain ⟨q,hq,elig⟩ := exists_
  obtain ⟨a,ha,_,hm⟩ := index.covers q hq elig
  obtain ⟨_,_,_,split_,_,_,_⟩ := first_row xs ⟨a,ha,hm⟩
  have ord := index.sorted
  rw [split_,List.pairwise_append] at ord
  have nd : cols.Nodup := List.pairwise_map.mpr (ord.1.imp fun lt eq => lt.ne (congrArg (key d) eq.symm))
  have cards := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup nd,List.length_map] at cards
  have := Finset.card_union_le (({x} : Finset ℝ)∪T.toFinset.image Prod.fst) (M.image Prod.fst)
  have := Finset.card_union_le ({x} : Finset ℝ) (T.toFinset.image Prod.fst)
  have mv : M.card ≤ 3 := nearest_three d near apart
  have nv : T.length ≤ 19 := wing_count_on d near apart spacing (region p near) bound
  have := Finset.card_image_le (s:=M) (f:=Prod.fst)
  have := Finset.card_image_le (s:=T.toFinset) (f:=Prod.fst)
  have := List.toFinset_card_le T
  simp only [Finset.card_singleton] at *
  omega

open PointerMachine FingerTree.Code FingerTree.Code.Flow

theorem guard_on {A : Set ℝ} (d : Bool) (loc : End→ℕ) (xs : List R) (m : Memory) (chain : Thread m.heap d loc xs) (arg : m.regs 0=head xs)
    {Q : Finset C} {X : Finset E} {x : ℝ} (index : Indexed d Q X xs x)
    (exists_ : ∃ p∈ends Q X, key d (face d p).1 ≤ key d x)
    (apart : (Q : Set C).PairwiseDisjoint PointCertificate.interval) (spacing : SpliceView.SpacedOn V G (fields Q X) A)
    (region : ∀ p, Nearest d Q X p x → ∀ z, key d z∈Ioo (key d p.point.1) (key d x) → z∈A)
    (bound : ∃ z∈fields Q X, key d x ≤ key d z.1) :
    ∃ n : Memory, ∃ p r, Trace (machine (blocks d)) (At d 0 m) (At d 4 n) 99 m.heap.keys.card ∧
      Preserves m n ∧ n.regs 0=.ptr (loc p) ∧ n.regs 4=.ptr r.addr ∧ r∈xs ∧ r.guard=some p ∧ Nearest d Q X p x := by
  obtain ⟨r,p,hit,mark,_,near,_⟩ := located index exists_
  obtain ⟨n,tr,keep,res,row⟩ := seek d loc xs m chain arg
  have nrows := skip_bound_on index exists_ apart spacing region bound
  obtain ⟨q,hq,elig⟩ := exists_
  obtain ⟨a,ha,_,hm⟩ := index.covers q hq elig
  obtain ⟨h,tail,_,sp,found_,_,_⟩ := first_row xs ⟨a,ha,hm⟩
  have eq : r=h := Option.some.inj (hit.symm.trans found_)
  exact ⟨n,p,r,tr.weaken (by omega) le_rfl,keep,by simpa [hit,mark,markWord] using res,row r hit,
    sp ▸ eq ▸ List.mem_append_right _ List.mem_cons_self,mark,near⟩

theorem guard (d : Bool) (loc : End→ℕ) (xs : List R) (m : Memory) (chain : Thread m.heap d loc xs) (arg : m.regs 0=head xs)
    {Q : Finset C} {X : Finset E} {x : ℝ} (index : Indexed d Q X xs x)
    (exists_ : ∃ p∈ends Q X, key d (face d p).1 ≤ key d x)
    (apart : (Q : Set C).PairwiseDisjoint PointCertificate.interval) (spacing : SpliceView.Spaced V G (fields Q X))
    (bound : ∃ z∈fields Q X, key d x ≤ key d z.1) :
    ∃ n : Memory, ∃ p r, Trace (machine (blocks d)) (At d 0 m) (At d 4 n) 99 m.heap.keys.card ∧
      Preserves m n ∧ n.regs 0=.ptr (loc p) ∧ n.regs 4=.ptr r.addr ∧ r∈xs ∧ r.guard=some p ∧ Nearest d Q X p x :=
  guard_on (A:=Set.univ) d loc xs m chain arg index exists_ apart spacing.on (fun _ _ _ _ => Set.mem_univ _) bound

end DCH.Merger.Physical.GuardSeek
