module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutView
import Mathlib.Tactic

/-! Scrubbing consumes only the old guard overlay, so every surviving
definition, locator and link remains available to either preparation. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore SpineFront
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical
open ArchivePath TaggedLane Crossing CutList Extract
namespace Retiring
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u u' : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s : ArchivePath.State}
  {x data : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  {vs : List Loc}
variable {base g k dst before rawHeap : Heap} {tab : IncidentTable} {ws : Port → Word}
  {mid : Machine} {d : Bool} {v z : Loc} {i : ℕ} {row : Row} {c : Cut}
  {gone : Finset Cut} {cs : List Cut}

open Start DisjointCoreBack DisjointCoreCreate RenewPrep MergerBands SymbolicCreate
variable {src out : Memory} {job : Work root I J K G u b flip p xs h f src out}
  {pre tail : List Loc} {left right : List Cut} {w : Renew.Window}

open TieBookWrapper (Mem)
open BackChain

structure Effect (g k : Heap) (cs : List Cut) : Prop where
  keys : k.keys = g.keys
  off : ∀ i ∉ cs.map Cut.addr, k.lookup i = g.lookup i
  on_ : ∀ i ∈ cs.map Cut.addr, ∃ r, g.lookup i = some r ∧ k.lookup i = some (clear r)

def Clean (g : Heap) (cs : List Cut) :=
  ∀ i ∈ cs.map Cut.addr, ∃ r, g.lookup i = some r ∧ clear r = r

theorem Effect.clean (act : Effect g k cs) : Clean k cs := by
  intro i m
  obtain ⟨r,_,lk⟩ := act.on_ i m
  refine ⟨_,lk,?_⟩
  funext j
  fin_cases j <;> rfl

theorem Effect.retain (act : Effect g k cs) (old : Clean g left) : Clean k left := by
  intro i m
  by_cases hit : i ∈ cs.map Cut.addr
  · exact act.clean _ hit
  obtain ⟨_,rd,eq⟩ := old _ m
  exact ⟨_,(act.off _ hit).trans rd,eq⟩

theorem Effect.fields (act : Effect g k cs) (i : ℕ) : Fields g k i body := by
  by_cases hit : i ∈ cs.map Cut.addr
  · obtain ⟨r,rd,lk⟩ := act.on_ i hit
    intro q read
    cases Option.some.inj (read.symm.trans rd)
    refine ⟨_,lk,?_⟩
    intro j m
    fin_cases j <;> first | rfl | simp [body] at m
  exact .of_eq (act.off i hit)

theorem Effect.view {sd : Bool} (act : Effect g k cs) (inc : cs ⊆ surviving job sd)
    (original : View job sd job.ext) (a : View job d g) : View job d k := by
  have keep {i : ℕ} {v : TaggedPoint} (rd : g.lookup i = some (cutPointRow v)) :
      k.lookup i = some (cutPointRow v) := by
    by_cases hit : i ∈ cs.map Cut.addr
    · obtain ⟨_,lk,out⟩ := act.on_ i hit
      cases Option.some.inj (lk.symm.trans rd)
      exact out.trans (congrArg some (by funext j;fin_cases j <;> rfl))
    exact (act.off i hit).trans rd
  refine ⟨a.deck.trans ⟨?_,fun _ _ => act.fields _⟩,
    fun c mc => ⟨keep (a.defs _ mc).1,keep (a.defs _ mc).2⟩,?_⟩
  · intro r rd
    obtain ⟨_,lk,same⟩ := act.fields root _ rd
    exact ⟨_,lk,fun _ m => same _ m.2⟩
  intro v mv
  have off := locator_off original.deck mv inc
  exact ⟨(act.off _ (fun n => off.1 ((Cut.addr_sub _).subset n))).trans (a.lane v mv).1,
    (act.off _ (fun n => off.2 ((Cut.addr_sub _).subset n))).trans (a.lane v mv).2⟩

theorem effect {post prev_ : Option ℕ} (a : Slice g post prev_ cs)
    (after_ : CutSlice k post prev_ cs) (keys : k.keys = g.keys)
    (off : ∀ i ∉ cs.map Cut.addr, k.lookup i = g.lookup i) : Effect g k cs := by
  refine ⟨keys,off,?_⟩
  clear off
  induction cs generalizing prev_ with
  | nil => simp
  | cons c cs ih =>
    intro i m
    rcases List.mem_cons.mp m with rfl | m
    · obtain ⟨_,rd,eq⟩ := a.1
      exact ⟨_,rd,after_.1.trans (congrArg some eq.symm)⟩
    exact ih a.2.2 after_.2.2 i m

theorem clean_slice {post prev_ : Option ℕ} (a : Slice g post prev_ cs)
    (clean : Clean g cs) : CutSlice g post prev_ cs := by
  induction cs generalizing prev_ with
  | nil => trivial
  | cons c cs ih =>
    obtain ⟨_,rd,eq⟩ := a.1
    obtain ⟨_,lk,cleaned⟩ := clean _ List.mem_cons_self
    cases Option.some.inj (rd.symm.trans lk)
    exact ⟨rd.trans (congrArg some (cleaned.symm.trans eq)),a.2.1,
      ih a.2.2 (fun i m => clean i (.tail _ m))⟩

theorem scrub {s : Mem} (split : Split s.heap g k)
    (deck : Shadow root d (left ++ cs ++ right) g)
    (cur : s.reg 0 = cutStart cs (right.map Cut.addr).head?)
    (stop : s.reg 10 = front (right.map Cut.addr)) (nil : s.reg 8 = .nil) :
    ∃ t a, walk.Runs s t (7*cs.length+1) s.size ∧ Split t.heap a k ∧ Effect g a cs ∧
      (∀ i : Fin 16, i ≠ 0 → t.reg i = s.reg i) ∧ t.reg 0 = front (right.map Cut.addr) := by
  have uniq := (List.nodup_cons.mp deck.choose_spec.1.unique).2
  rw [List.map_append,List.map_append] at uniq
  have simple := (List.nodup_append.mp (List.nodup_append.mp uniq).1).2.1
  obtain ⟨_,_,go,part,keys,after_,off,reg,hd⟩ := walk_runs deck.slice split simple cur stop nil
  exact ⟨_,_,go,part,effect deck.slice after_ keys off,reg,hd⟩

end Retiring
end DCH.Unified.Merger.PhysMergerFinal.Finish
