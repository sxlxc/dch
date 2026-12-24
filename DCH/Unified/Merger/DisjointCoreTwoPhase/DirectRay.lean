module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Intervals
public import DCH.Unified.Merger.DisjointCoreTwoPhase.LaneReads
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap)
open PerturbCmp DisjointCoreCreate.Anchors SymbolicApply DisjointCoreTwoPhase.Scan
open scoped Classical

namespace Direct
variable {x : Data} {s : State} {f : Heap} {z : SiteData} {d : Line} {back : Bool}
    {p q l r w stop : Word} {pre vs post : List Loc} {τ : Params}
    {S T : Finset Point} {G : Finset Shortcut} {c : PointCertificate S T G}

def samples (x : Data) (b back : Bool) (vs : List Loc) :=
  if back then (points x b true vs).reverse else points x b false vs

def swept (ray : SymShortcut) : List TaggedPoint → List TaggedPoint
  | [] => []
  | v::vs => v :: (if strictlyAbove v ray then swept ray vs else [])

theorem split_tests (ray : SymShortcut) (ys : List TaggedPoint) :
    swept ray ys ++ rest ray ys = ys := by
  induction ys with
  | nil => rfl
  | cons v ys ih =>
    by_cases e : strictlyAbove v ray = true <;> simp [swept,rest,e,ih]

def hitLocator (back : Bool) (a : Loc) (b : Option Loc) : Word :=
  .ptr (if back then a else b.getD a).addr

/-- Ordinary edges and walls have actual lane endpoints. A shortcut
is sampled at its endpoint cache, through the locator owning the cut. -/
def Guard (f : Heap) (back : Bool) (a : Loc) (b : Option Loc) (cursor : Word) :=
  cursor = hitLocator back a b ∨ ∃ (i : ℕ) (row : TieBookWrapper.Row) (cut : Cut) (before tail : Word),
    cursor = .ptr i ∧ f.lookup i = some row ∧ row 7 = .ptr cut.addr ∧
    f.lookup cut.addr = some (cutRow cut before tail) ∧ a = cut.left ∧ b = some cut.right

theorem guard_of_hit {a : Loc} {b : Option Loc} {cur bit : Word}
    (h : Hit f back cur bit a b) : Guard f back a b cur := by
  cases h with
  | wall => left;cases back <;> rfl
  | edge _ _ _ _ _ _ order =>
    left
    cases back <;> simp only [Bool.false_eq_true,ite_true,ite_false,Prod.mk.injEq] at order <;>
      rw [order.1,order.2] <;> rfl
  | cut lk owner row => exact .inr ⟨_,_,_,_,_,rfl,lk,owner,row,rfl,rfl⟩

/-- A physical ray run on an interval of the opposite lane. The charge
includes the final comparison and excludes the entire unvisited suffix. -/
theorem ray_runs (live : Live x f (!z.polarity))
    (eq : x.lane (!z.polarity) = pre ++ vs ++ post)
    (pos : (low s).reg 0 = .ptr z.addr)
    (hd : s.heap.lookup z.addr = some (siteRow z p q l r w))
    (bd : s.heap.lookup (boundary z back).addr = some (boundRow (boundary z back) stop))
    (cur : (if back then r else l) = if back then last (pre ++ vs) else first (vs ++ post))
    (end_ : stop = if back then last pre else first post)
    (apart : z.addr ≠ (boundary z back).addr) (pending : (boundary z back).kind = .awaiting)
    (line : (boundary z back).line = some d) (rd : s.heap.lookup d.addr = some (lineRow d))
    (ca : Shadow.Cache s.heap d.a) (cb : Shadow.Cache s.heap d.b)
    (head : z.addr ≠ d.addr) (other : (boundary z back).addr ≠ d.addr)
    (inc : Seed.Contains f s.heap) (free : z.addr ∉ f) (off : (boundary z back).addr ∉ f)
    (sep : d.addr ∉ f)
    (wall : ∀ v ∈ x.lane (!z.polarity), ∀ row, f.lookup v.addr = some row →
      row (link back) = stop → row 7 = .nil)
    (edge : Adjacent (upperVertices S) (d.a.eval τ) (d.b.eval τ))
    (origin : (endpoint back d.a d.b).eval τ = c.origin)
    (vertex : (boundary z back).vertex.eval τ = c.origin)
    (al : Aligned τ f back d (samples x (!z.polarity) back vs) (x.lane (!z.polarity)) c) :
    let tests := samples x (!z.polarity) back vs
    ∃ a b rt t k, (rayRoutine back).Runs s t k s.size ∧
      t.heap.lookup d.addr = some (lineRow (record d a b rt)) ∧
      (∃ guard, Guard s.heap back a b guard ∧
        t.heap.lookup z.addr = some (siteRow (finished z back d a b rt) p q
          (if back then l else guard) (if back then guard else r) w)) ∧
      (d.a.eval τ).1 < (d.b.eval τ).1 ∧ (∀ u ∈ b, (a.eval τ).1 < (u.eval τ).1) ∧
      (boundary (finished z back d a b rt) back).matches τ back (.selected c) ∧
      sliceLen t.heap (back,finished z back d a b rt) = (rest (rayLine d) tests).length + 1 ∧
      k ≤ C_slice * (swept (rayLine d) tests).length + 69 := by
  intro tests
  have path : Path f back stop (if back then r else l) tests := by
    rw [cur,end_]
    cases back
    · exact live.forward eq
    exact (live.backward eq).1
  have on_ : On (x.lane (!z.polarity)) (if back then r else l) := by
    rw [cur,eq,List.append_assoc]
    cases back
    · exact first_on (by simp)
    exact last_on (by rw [← List.append_assoc];simp)
  have ready : Ready s.heap z back (rayLine d) p q l r w stop tests := by
    refine ⟨hd,bd,apart,pending,?_,f,inc,free,off,?_,path⟩
    · rw [line]
      exact ⟨d.addr,.nil,.nil,rfl,_,_,_,rd,rfl,rfl,rfl,rfl,⟨_,ca,rfl,rfl,rfl⟩,_,cb,rfl,rfl,rfl⟩
    intro y m
    rw [line] at m
    exact (Option.mem_some_iff.mp m).symm ▸ sep
  obtain ⟨a,b,input,geom,ord⟩ :=
    al.input edge origin vertex ready line rd head other inc free off on_ wall path
  obtain ⟨rt,t,k,go,_,_,_,header,_,written,cert,len,cost⟩ := rayRoutine_runs pos input
  obtain ⟨_,sub,_,_,hit⟩ := input.source
  rw [show (finished z back d a b rt).addr = z.addr by cases back <;> rfl] at header
  refine ⟨a,b,rt,t,k,go,written,⟨_,guard_of_hit (hit.mono sub),header⟩,
    edge.2.2.1,ord,cert geom,len,?_⟩
  have bill := congrArg List.length (split_tests (rayLine d) tests)
  rw [List.length_append] at bill
  have same : siteReserve (finished z back d a b rt) = siteReserve z := by cases back <;> rfl
  rw [same,sliceLen_eq hd bd (path_mono path inc),len,Nat.add_sub_cancel,← bill,Nat.mul_add] at cost
  dsimp only [tests] at cost ⊢
  omega

end Direct
end DCH.Unified.Merger.DisjointCoreTwoPhase
