module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.LiveFrame
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Narrow
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase.Direct
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap)
open PerturbCmp SymbolicApply DisjointCoreTwoPhase.Scan
open scoped Classical

variable {x : Data} {s : State} {f : Heap} {z : SiteData} {d : Line} {back : Bool}
    {p q w : Word} {pre mid post : List Loc} {u v a : Loc} {b : Option Loc}

def inheritedTests (x : Data) (side back : Bool) (u v : Loc) (mid : List Loc) :=
  if back then (points x side true (mid ++ [v])).reverse else points x side false (u::mid)

/-- After the one header write, both directions of the next split can
start on the same lane. All tests except the guard reduce its width. -/
theorem inherited_ray_runs (live : Live x f (!z.polarity))
    (eq : x.lane (!z.polarity) = pre ++ u :: (mid ++ v :: post))
    (inc : Seed.Contains f s.heap) (free : z.addr ∉ f) (off : (boundary z back).addr ∉ f)
    (sep : d.addr ∉ f) (pos : (low s).reg 0 = .ptr z.addr)
    (input : RayInput s.heap z back d a b p q (.ptr u.addr) (.ptr v.addr) w
      (if back then .ptr u.addr else .ptr v.addr) (inheritedTests x (!z.polarity) back u v mid)) :
    let tests := inheritedTests x (!z.polarity) back u v mid
    let spent := (swept (rayLine d) tests).length
    ∃ rt t k l r n, let y := finished z back d a b rt
      (rayRoutine back).Runs s t k s.size ∧
      t.heap.lookup y.addr = some (siteRow y p q l r w) ∧
      t.heap.lookup d.addr = some (lineRow (record d a b rt)) ∧
      Guard s.heap back a b (if back then r else l) ∧
      Bracket x (!z.polarity) l r n ∧ Live x t.heap (!z.polarity) ∧
      (∃ ls rs, Cursors t.heap l r ls rs ∧ ls.length = n ∧ rs.length = n) ∧
      (∀ i, i ∈ t.heap ↔ i ∈ s.heap) ∧
      (∀ {S T G τ} {c : PointCertificate S T G}, Scan.Geometry τ z back d a b c →
        (boundary y back).matches τ back (.selected c)) ∧
      n + spent = mid.length + 2 ∧ k ≤ C_slice * spent + 69 := by
  intro tests spent
  obtain ⟨rt,t,k,go,_,_,hp,hd,_,line,cert,len,bill⟩ := rayRoutine_runs pos input
  let cur := lastAt s.heap back (rayLine d) tests (if back then .ptr v.addr else .ptr u.addr) .nil
  let l := if back then Word.ptr u.addr else cur
  let r := if back then cur else Word.ptr v.addr
  let n := (rest (rayLine d) tests).length + 1
  have bracket : Bracket x (!z.polarity) l r n := by
    cases back
    · exact narrow_forward (live.mono inc) _ .nil eq
    exact narrow_backward (live.mono inc) _ .nil eq
  have keep : Seed.Contains f t.heap := by
    intro i row lk
    have m := Finmap.mem_of_lookup_eq_some lk
    rw [hp,change,Finmap.lookup_insert_of_ne _ (show i ≠ d.addr from fun h => sep (h ▸ m)),
      Finmap.lookup_insert_of_ne _ (show i ≠ z.addr from fun h => free (h ▸ m)),
      Finmap.lookup_insert_of_ne _ (show i ≠ (boundary z back).addr from fun h => off (h ▸ m))]
    exact inc _ _ lk
  have out := live.mono keep
  refine ⟨rt,t,k,l,r,n,go,hd,line,?_,bracket,out,bracket.paths out,?_,cert,?_⟩
  · obtain ⟨_,sub,_,_,hit⟩ := input.source
    rw [show (if back then r else l) = cur by cases back <;> rfl]
    exact guard_of_hit (hit.mono sub)
  · intro i
    have a := Finmap.mem_of_lookup_eq_some input.data
    have c := Finmap.mem_of_lookup_eq_some input.scan.site
    have e := Finmap.mem_of_lookup_eq_some input.scan.bound
    simp only [hp,change,Finmap.mem_insert]
    exact ⟨fun h => by rcases h with rfl|rfl|rfl|m <;> assumption,fun m => .inr (.inr (.inr m))⟩
  have size : tests.length = mid.length + 1 := by cases back <;> simp [tests,inheritedTests,points]
  have charge : spent + (rest (rayLine d) tests).length = tests.length := by
    unfold spent
    rw [← List.length_append,split_tests]
  have path : Path f back (if back then .ptr u.addr else .ptr v.addr)
      (if back then .ptr v.addr else .ptr u.addr) tests := by
    cases back
    · exact (cursors live eq).right
    exact (cursors live eq).left
  have before := sliceLen_eq input.scan.site input.scan.bound (Scan.path_mono path inc)
  have same : siteReserve (finished z back d a b rt) = siteReserve z := by cases back <;> rfl
  rw [same,len,Nat.add_sub_cancel,before] at bill
  change k + _ + C_slice * (rest (rayLine d) tests).length ≤ _ + C_slice * tests.length + 69 at bill
  rw [← charge,Nat.mul_add] at bill
  unfold n
  omega

end DCH.Unified.Merger.DisjointCoreTwoPhase.Direct
