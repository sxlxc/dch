module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecProjection
public import DCH.Unified.Merger.SpineFront.View
import Mathlib.Tactic

/-! A view retains the original graph and directory. Its placement only changes the shortcut word of an interior vertex. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

open SpineCore.Extract DisjointCoreFront
variable {D : ℕ → Prop} {base outer logical actual : Heap} {tab : IncidentTable}

theorem packedRow {u : IncidentRec} (packed : Packed D h g)
    (rd : h.lookup i = some (DisjointCore.pinned row u)) (ok : row 7 ≠ .scalar 1) :
    (scalarTag g i ↔ D i) ∧ g.lookup i = some (viewLoc g i row u) := by
  have iff_ : scalarTag g i ↔ D i := by
    constructor
    · rintro ⟨r,rd',tag⟩
      obtain rfl := Option.some.inj (rd'.symm.trans (packed.read rd))
      by_contra outside
      rw [compress_keep outside] at tag
      exact ok tag
    exact fun hit => ⟨_,packed.read rd,compress_mark hit⟩
  refine ⟨iff_,?_⟩
  by_cases m : D i
  · rw [packed.read rd,viewLoc,ite_eq_left (iff_.mpr m),compress,ite_eq_left m]
  rw [plainViewRow (mt iff_.mp m),packed.keep m,rd]

theorem projectedGraph (live : LiveGraph x root base outer tab)
    (masks : ∀ i, D i → Deep x i) (inside : ∀ i, D i → Interior x i) (old : Packed D outer g) :
    ViewGraph x root base g tab ∧ ∀ v ∈ x.all, scalarTag g v.addr ↔ D v.addr := by
  have a (v) (m : v ∈ x.all) (r : Row) (rd : base.lookup v.addr = some r) :
      (scalarTag g v.addr ↔ D v.addr) ∧ g.lookup v.addr = some (viewLoc g v.addr r (tab v)) := by
    apply packedRow old (live.placed.loc _ (List.mem_toFinset.mpr m) r rd)
    obtain ⟨_,_,read,_,_,tag⟩ := live.graph.baseRows m
    rw [Option.some.inj (rd.symm.trans read),tag];exact opt_one
  have key (v) (m : v ∈ x.all) : scalarTag g v.addr ↔ D v.addr := by
    obtain ⟨_,_,rd,_⟩ := live.graph.baseRows m
    exact (a _ m _ rd).1
  refine ⟨⟨live.graph,?_,live.owners,live.origins,live.hits,
    ⟨outer,live,fun _ off => old.keep (fun hit => off (masks _ hit).addr)⟩,
    fun _ m yes => inside _ ((key _ m).mp yes)⟩,key⟩
  refine ⟨old.keys.trans live.placed.keys,live.placed.fresh,live.placed.inj,?_,
    fun _ m _ rd => (a _ (List.mem_toFinset.mp m) _ rd).2,?_,?_⟩
  · intro v m
    refine (old.keep ?_).trans (live.placed.rows _ m)
    intro hit
    obtain ⟨w,mw,eq,_⟩ := (masks _ hit).loc
    obtain ⟨_,_,rd,_⟩ := live.graph.baseRows mw
    exact live.placed.fresh _ m (eq ▸ Finmap.mem_of_lookup_eq_some rd)
  · intro v m
    refine (old.keep ?_).trans (live.placed.cache _ m)
    intro hit
    obtain ⟨_,mw,eq,_⟩ := (masks _ hit).loc
    exact (live.graph.separate mw (List.mem_toFinset.mp m)).1 eq
  intro i m off
  refine (old.keep ?_).trans (live.placed.keep i m off)
  intro hit
  obtain ⟨w,mw,eq,_⟩ := (masks _ hit).loc
  exact (off _ (List.mem_toFinset.mpr mw)).1 eq.symm

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
