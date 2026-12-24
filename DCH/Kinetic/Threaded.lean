module

public import DCH.Kinetic.ChainLookup

/-! A primary root's forward links have private natural-number addresses.
Points are the payload. Ordered-tree searches retrieve the address on a
seek. A scan follows the address already in its record. -/

@[expose] public section
noncomputable section

namespace DCH.Kinetic.Threaded

open ChainTree Merger Cslib.Algorithms.Lean

structure Tag where
  point : Point
  name : ℕ
  deriving DecidableEq

structure Cell where
  point : Point
  forward : Option Tag

abbrev Heap := ℕ → Option Cell

def Order (xs : List Tag) := xs.Pairwise (fun a b => b.point.1 < a.point.1)

def test (p : Point) (v : Tag) := decide (v.point.1 ≤ p.1)

theorem monotone {xs p} (sorted : Order xs) : MonotoneTest (test p) xs :=
  sorted.imp (fun lt ha => decide_eq_true (lt.le.trans (of_decide_eq_true ha)))

theorem hit {l r : List Tag} {v : Tag} (sorted : Order (l++v::r)) :
    (l++v::r).find? (test v.point) = some v := by
  have prev := (List.pairwise_append.mp sorted).2.2
  have skip : l.find? (test v.point) = none := List.find?_eq_none.mpr fun a mem h =>
    (prev a mem v (by simp)).not_ge (of_decide_eq_true h)
  simp [test,List.find?_append,skip]

abbrev Tree := Option (Root Tag)

def lookup (s : Tree) (p : Point) := s.map (fun t => findLeaf (test p) t.tree)

theorem lookup_ok {s : Tree} {l r : List Tag} {v : Tag}
    (src : sequence s = l++v::r) (sorted : Order (sequence s)) : lookup s v.point = some v := by
  cases s with
  | none => simp [ChainTree.sequence] at src
  | some t =>
    apply congrArg some
    apply search_ok _ _ (monotone sorted)
    change (sequence (some t)).find? _ = _
    rw [src] at sorted ⊢
    exact hit sorted

def edit (s : Tree) (p : Point) (xs : List Tag) : TimeM ℕ Tree :=
  match s with
  | none => ⟨none,1⟩
  | some t =>
    let z := replace t (test p) xs
    ⟨z.1,z.2⟩

theorem edit_ok {s : Tree} {l r : List Tag} {v : Tag} (src : sequence s = l++v::r)
    (sorted : Order (sequence s)) (xs : List Tag) : sequence (edit s v.point xs).ret = l++xs++r := by
  cases s with
  | none => simp [ChainTree.sequence] at src
  | some t =>
    have found : findLeaf (test v.point) t.tree = v := Option.some.inj (lookup_ok src sorted)
    obtain ⟨⟨L,R,split,after_⟩,_⟩ := replace_ok t (test v.point) xs
    rw [found,src] at split
    rw [src] at sorted
    have a := (List.pairwise_append.mp sorted).2.2
    have b := (List.pairwise_cons.mp (List.pairwise_append.mp sorted).2.1).1
    obtain ⟨rfl,_,rfl⟩ := (List.append_cons_inj_of_notMem (fun h => (a v h v (by simp)).false)
      (fun h => (b v h).false)).mp split
    exact after_

theorem edit_cost (s : Tree) (p : Point) (xs : List Tag) :
    (edit s p xs).time ≤ 35*(sequence s).length.log2+8*xs.length+2 := by
  cases s with
  | none => change 1 ≤ _; omega
  | some t => exact (replace_ok t (test p) xs).2

def tags (next : ℕ) : List Point → List Tag
  | [] => []
  | p::rest => ⟨p,next⟩ :: tags (next+1) rest

theorem tags_points (xs : List Point) (base : ℕ) : (tags base xs).map Tag.point = xs := by
  induction xs generalizing base with
  | nil => rfl
  | cons a xs ih => simp [tags,ih]

theorem tags_names (xs : List Point) (base : ℕ) :
    (tags base xs).map Tag.name = List.range' base xs.length := by
  induction xs generalizing base with
  | nil => rfl
  | cons a xs ih => simp [tags,ih,List.range']

theorem tags_length (xs : List Point) (base : ℕ) : (tags base xs).length = xs.length := by
  simpa using congrArg List.length (tags_points xs base)

def Follows (h : Heap) : List Tag → Option Tag → Prop
  | [], _ => True
  | a::xs, z => h a.name = some ⟨a.point,xs.head?.or z⟩ ∧ Follows h xs z

theorem follows_append (h : Heap) (xs ys : List Tag) (z : Option Tag) :
    Follows h (xs++ys) z ↔ Follows h xs (ys.head?.or z) ∧ Follows h ys z := by
  induction xs with
  | nil => simp [Follows]
  | cons a xs ih =>
    simp only [List.cons_append,Follows,ih,List.head?_append,and_assoc]
    cases xs <;> simp

theorem follows_congr {h h' : Heap} {xs : List Tag} {z} (ok : Follows h xs z)
    (agree : ∀ a ∈ xs, h' a.name = h a.name) : Follows h' xs z := by
  induction xs with
  | nil => trivial
  | cons a xs ih =>
    exact ⟨(agree a (by simp)).trans ok.1,ih ok.2 fun b hb => agree b (List.mem_cons_of_mem _ hb)⟩

theorem follows_at {h : Heap} {l r : List Tag} {a : Tag} {z} (ok : Follows h (l++a::r) z) :
    h a.name = some ⟨a.point,r.head?.or z⟩ := ((follows_append ..).mp ok).2.1

/-- Write the fresh chain and attach its last record to the supplied successor.
The caller retains all old cells until the primary block is reclaimed. -/
def install (h : Heap) (xs : List Tag) (tail : Option Tag) : Heap :=
  match xs with
  | [] => h
  | a::r => Function.update (install h r tail) a.name (some ⟨a.point,r.head?.or tail⟩)

theorem install_other (h : Heap) (xs : List Tag) (tail : Option Tag) (n : ℕ)
    (absent : n ∉ xs.map Tag.name) : install h xs tail n = h n := by
  induction xs with
  | nil => rfl
  | cons a r ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at absent
    simpa only [install,Function.update_of_ne absent.1] using ih absent.2

theorem installed (h : Heap) (xs : List Tag) (tail : Option Tag) (nd : (xs.map Tag.name).Nodup) :
    Follows (install h xs tail) xs tail := by
  induction xs with
  | nil => trivial
  | cons a r ih =>
    obtain ⟨absent,distinct⟩ := List.nodup_cons.mp nd
    refine ⟨by simp [install],follows_congr (ih distinct) (fun b mem => ?_)⟩
    have ne : b.name ≠ a.name := fun eq => absent (eq ▸ List.mem_map_of_mem mem)
    simp [install,Function.update_of_ne ne]

/-- Update the endpoint just before a removed leaf. Its address was located
by the balanced index. The new target comes from an allocated or cached tag. -/
def redirect (h : Heap) (prev next : Option Tag) : Heap :=
  match prev with
  | none => h
  | some a => Function.update h a.name (some ⟨a.point,next⟩)

theorem redirect_other (h : Heap) (a n : Option Tag) (p : Tag)
    (away : ∀ q ∈ a, p.name ≠ q.name) : redirect h a n p.name = h p.name := by
  cases a with
  | none => rfl
  | some q => exact Function.update_of_ne (away q rfl) ..

theorem redirect_ok {h : Heap} {xs : List Tag} {old : Option Tag} (next : Option Tag)
    (ok : Follows h xs old) (nd : (xs.map Tag.name).Nodup) :
    Follows (redirect h xs.getLast? next) xs next := by
  induction xs generalizing old with
  | nil => trivial
  | cons a xs ih =>
    cases xs with
    | nil => simp [Follows,redirect]
    | cons b r =>
      have ns := List.nodup_cons.mp nd
      have agree : ∀ q ∈ (b::r).getLast?, a.name ≠ q.name := by
        intro q hq eq
        exact ns.1 (eq ▸ List.mem_map_of_mem (List.mem_of_mem_getLast? hq))
      have last : (a::b::r).getLast? = (b::r).getLast? := rfl
      rw [last]
      refine ⟨(redirect_other h _ next a agree).trans ok.1,ih ok.2 ns.2⟩

end DCH.Kinetic.Threaded
