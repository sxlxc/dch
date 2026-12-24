module
public import DCH.Unified.Merger.DisjointCoreWindow.CutGate
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace CutList

open SymbolicApply Scrubbing
variable {s t : Store R_win 10} {x : Data} {r : ℕ} {a : Anchors} {lo hi : Loc}
  {core h f : Heap} {alive b : Bool} {B : Inputs} {params : Params} {view : SpliceView}
  {U : Finset Point} {c : Cut}

structure TestCase (x : Data) (b : Bool) (a : Anchors) (lo hi : Loc) (params : Params)
    (B : Inputs) (U : Finset Point) (view : SpliceView) : Prop where
  direction : Direction params B x b
  lane : [lo,a.pivot,hi] ⊆ x.lane b
  left : view.leftEnd = some (lo.eval params)
  old : view.old = a.pivot.eval params
  right : view.rightEnd = some (hi.eval params)
  valid : view.Valid (B.side b).toFinset U

def FreshHit (x : Data) (b : Bool) (a : Anchors) (params : Params) (view : SpliceView) :=
  ∃ c ∈ x.cuts b, a.pivot.shortcut = some c.addr ∧ ∃ k, c.symbolic.evalOption params = some k ∧
    ∃ q ∈ view.fresh, k.height q.1 < q.2

theorem TestCase.expiry (tst : TestCase x b a lo hi params B U view)
    (graph : Graph x r h) (flag : alive = true ↔ FreshHit x b a params view)
    (mc : c ∈ x.cuts b) (owner : a.pivot.shortcut = some c.addr) :
    c ∈ expired x params b U ↔ Needed a lo hi alive := by
  have mp := tst.lane (by simp : a.pivot ∈ [lo,a.pivot,hi])
  obtain ⟨k,ev,_⟩ := (tst.direction.owners _ mp _ mc).mp owner
  have atGuard (v : Loc) (m : v ∈ [lo,a.pivot,hi]) :
      a.pivot.shortcut = v.shortcut ↔ k.height (v.eval params).1 < (v.eval params).2 := by
    rw [owner,eq_comm,tst.direction.owners _ (tst.lane m) _ mc]
    simp [ev]
  have hit : alive = true ↔ ∃ q ∈ view.fresh, k.height q.1 < q.2 := by
    rw [flag]
    constructor
    · rintro ⟨d,md,e,l,el,w⟩
      obtain rfl := cut_addr_inj graph mc md (Option.some.inj (owner.symm.trans e))
      obtain rfl := Option.some.inj (ev.symm.trans el)
      exact w
    exact fun w => ⟨_,mc,owner,_,ev,w⟩
  rw [expired,Finset.mem_filter,List.mem_toFinset]
  simp only [mc,true_and,ev,Option.some.injEq,exists_eq_left']
  rw [expires_iff tst.direction mp tst.old tst.valid mc ev]
  have nonempty : a.pivot.shortcut ≠ none := by simp [owner]
  simp only [Needed,owner.symm,true_and,SpliceView.patch,tst.left,tst.right,
    Option.toList_some,List.forall_mem_append,List.forall_mem_singleton]
  rw [and_iff_right nonempty,ne_eq,atGuard lo (by simp),ne_eq,atGuard hi (by simp)]
  have miss : alive = false ↔ ¬ (∃ q ∈ view.fresh, k.height q.1 < q.2) := by
    rw [← hit];cases alive <;> simp
  rw [miss]
  push Not
  tauto

theorem TestCase.nonempty (tst : TestCase x b a lo hi params B U view)
    (graph : Graph x r h) (flag : alive = true ↔ FreshHit x b a params view) :
    (expired x params b U).Nonempty ↔ Needed a lo hi alive := by
  have mp := tst.lane (by simp : a.pivot ∈ [lo,a.pivot,hi])
  constructor
  · rintro ⟨c,m⟩
    obtain ⟨mem,k,ev,off⟩ := Finset.mem_filter.mp m
    have mc := List.mem_toFinset.mp mem
    have owner := ((expires_iff tst.direction mp tst.old tst.valid mc ev).mp off).1
    exact (tst.expiry graph flag mc owner).mp m
  intro yes
  obtain ⟨i,e⟩ := Option.ne_none_iff_exists'.mp yes.1
  have mem := graph.shortcut _ (inAll mp) i e
  rw [lane_side graph mp] at mem
  obtain ⟨c,mc,rfl⟩ := List.mem_map.mp mem
  exact ⟨c,(tst.expiry graph flag mc e).mpr yes⟩

end CutList

end DCH.Unified.Merger.DisjointCoreWindow
