module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Divide
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open SymbolicApply PerturbCmp
namespace Direct

def first (xs : List Loc) := front (xs.map Loc.addr)
def last (xs : List Loc) := DCH.Unified.JoinDelete.optPtr (xs.map Loc.addr).getLast?

/-- Lane describes the base image. The incident index can update field 6
of each locator and field 7 of its cache in the live heap. -/
structure Live (x : Data) (h : Heap) (b : Bool) : Prop where
  base : ∃ g, Lane x g b ∧ ∀ v ∈ x.lane b, ∀ r, g.lookup v.addr = some r →
    ∃ w, h.lookup v.addr = some (Function.update r 6 w)
  cache : ∀ v ∈ x.lane b, Shadow.Cache h v
  cut : ∀ c ∈ x.cuts b, ∃ before tail, h.lookup c.addr = some (cutRow c before tail)
  definitions : ∀ c ∈ x.cuts b, h.lookup c.left.cache = some (cutPointRow c.left.point) ∧
    h.lookup c.right.cache = some (cutPointRow c.right.point)
  owner : ∀ v ∈ x.lane b, ∀ i ∈ v.shortcut,
    ∃ c ∈ x.cuts b, c.addr = i

variable {x : Data} {h : Heap} {b : Bool} {xs ys : List Loc}

theorem Live.row (live : Live x h b) {v : Loc} (eq : x.lane b = xs ++ v::ys) :
    ∃ r, h.lookup v.addr = some r ∧ r 1 = first ys ∧ r 2 = Word.ptr v.cache ∧
      r 3 = last xs ∧ r 7 = DCH.Unified.JoinDelete.optPtr v.shortcut ∧
      TaggedPointRow h v.cache v.point := by
  obtain ⟨g,lane,loc⟩ := live.base
  have len : xs.length < (x.lane b).length := by simp [eq]
  have at_ : (x.lane b)[xs.length] = v := by simp [eq]
  obtain ⟨_,_,_,p,q,_,lk⟩ := lane.cells _ len
  rw [at_] at lk
  have mem : v ∈ x.lane b := by simp [eq]
  obtain ⟨w,rd⟩ := loc v mem _ lk
  refine ⟨_,rd,?_,rfl,?_,rfl,_,live.cache v mem,rfl,rfl,rfl⟩
  · change next _ _ = _
    rw [eq,List.map_append,next,first,front,List.getElem?_append_right (by simp)]
    simp [List.head?_eq_getElem?]
  change prev _ _ = _
  rw [prev,eq,← List.map_take,List.take_left]
  rfl

def sample (x : Data) (b back : Bool) (v : Loc) : Loc :=
  if m : ∃ c ∈ x.cuts b, v.shortcut = some c.addr then
    if back then m.choose.left else m.choose.right
  else v

def points (x : Data) (b back : Bool) (vs : List Loc) :=
  vs.map fun v => (sample x b back v).point

theorem Live.payload (live : Live x h b) {v : Loc} (mem : v ∈ x.lane b)
    {r : TieBookWrapper.Row} (cache : r 2 = .ptr v.cache)
    (own : r 7 = DCH.Unified.JoinDelete.optPtr v.shortcut) (back : Bool) :
    let u := sample x b back v
    RayBit.Payload h back r u.cache ∧ TaggedPointRow h u.cache u.point := by
  unfold sample
  split
  next m =>
    obtain ⟨mc,eq⟩ := m.choose_spec
    obtain ⟨before,tail,lk⟩ := live.cut _ mc
    obtain ⟨l,r'⟩ := live.definitions _ mc
    rw [eq] at own
    change r 7 = .ptr m.choose.addr at own
    cases back
    · exact ⟨.shortcut own lk rfl,_,r',rfl,rfl,rfl⟩
    exact ⟨.shortcut own lk rfl,_,l,rfl,rfl,rfl⟩
  next m =>
    have empty : v.shortcut = none := by
      cases eq : v.shortcut with
      | none => rfl
      | some i =>
        obtain ⟨c,hc,rfl⟩ := live.owner v mem i eq
        exact (m ⟨c,hc,eq⟩).elim
    rw [empty] at own
    exact ⟨.vertex own cache,_,live.cache _ mem,rfl,rfl,rfl⟩

private theorem extend (live : Live x h b) (eq : x.lane b = xs ++ ys)
    (pre : Path h true .nil (last xs) (points x b true xs).reverse) :
    Path h true .nil (last (x.lane b)) (points x b true (x.lane b)).reverse ∧
    Path h false .nil (first ys) (points x b false ys) := by
  induction ys generalizing xs with
  | nil =>
    rw [List.append_nil] at eq
    rw [eq]
    exact ⟨pre,.done⟩
  | cons v ys ih =>
    obtain ⟨r,lk,n,p,a,o,_⟩ := live.row eq
    have mem : v ∈ x.lane b := by simp [eq]
    obtain ⟨leftPay,leftPt⟩ := live.payload mem p o true
    obtain ⟨rightPay,rightPt⟩ := live.payload mem p o false
    have more : Path h true .nil (last (xs ++ [v])) (points x b true (xs ++ [v])).reverse := by
      rw [last,points,List.map_append,List.map_append,List.reverse_append]
      simp only [List.map_singleton,List.getLast?_append,List.getLast?_singleton,
        List.reverse_singleton,List.singleton_append]
      exact .step (by simp) lk leftPay leftPt (show Path h true .nil (r 3) _ by rwa [a])
    obtain ⟨left,right⟩ := ih (xs:=xs++[v]) (by simpa using eq) more
    exact ⟨left,.step (by simp) lk rightPay rightPt (show Path h false .nil (r 1) _ by rwa [n])⟩

theorem Live.paths (live : Live x h b) :
    Path h true .nil (last (x.lane b)) (points x b true (x.lane b)).reverse ∧
    Path h false .nil (first (x.lane b)) (points x b false (x.lane b)) :=
  extend (xs:=[]) live rfl .done

theorem Live.partition (live : Live x h b) (eq : x.lane b = xs ++ ys) :
    ∃ a c, Path h true a (last (x.lane b)) (points x b true ys).reverse ∧
      Path h true .nil a (points x b true xs).reverse ∧
      Path h false c (first (x.lane b)) (points x b false xs) ∧ Path h false .nil c (points x b false ys) ∧
      distance h true .nil a + distance h false .nil c = (x.lane b).length := by
  obtain ⟨rev,fwd⟩ := live.paths
  rw [eq,points,List.map_append,List.reverse_append] at rev
  rw [eq,points,List.map_append] at fwd
  obtain ⟨a,p,q,_⟩ := rev.partition
  obtain ⟨c,r,s,_⟩ := fwd.partition
  rw [eq]
  exact ⟨a,c,p,q,r,s,by rw [q.measure,s.measure];simp⟩

end Direct

end DCH.Unified.Merger.DisjointCoreTwoPhase
