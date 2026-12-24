module
public import DCH.Unified.Merger.DisjointCoreWindow.CutFrame
public import DCH.Merger.ApplyShortcuts
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

namespace CutList

def ownerAt (x : Data) (t : Params) (v : Loc) :=
  (linkedCut x v).bind fun c => c.symbolic.evalOption t

def owners (x : Data) (t : Params) (lo p hi : Loc) (view : SpliceView) :
    SpliceView.AnchorOwners view := ⟨ownerAt x t lo,ownerAt x t p,ownerAt x t hi⟩

variable {x : Data} {r : ℕ} {h : Heap} {d : Bool} {J : Inputs} {t : Params}
  {v lo p hi : Loc} {view : SpliceView} {U : Finset Point} {c : Cut} {k : Shortcut}

theorem owner_correct (graph : Graph x r h) (dir : Direction t J x d)
    (mv : v ∈ x.lane d) (k : Shortcut) :
    ownerAt x t v = some k ↔ k ∈ x.family t d ∧ k.height (v.eval t).1 < (v.eval t).2 := by
  rw [ownerAt,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨c,link,ev⟩
    have mc : c ∈ x.cuts d := by
      rw [← lane_side graph mv]
      exact List.mem_of_find?_eq_some link
    exact ⟨List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨c,mc,ev⟩),
      (linked_strict graph dir mv mc ev).mp link⟩
  rintro ⟨mem,lt⟩
  obtain ⟨c,mc,ev⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp mem)
  exact ⟨c,(linked_strict graph dir mv mc ev).mpr lt,ev⟩

theorem owners_correct (graph : Graph x r h) (dir : Direction t J x d)
    (lane : [lo,p,hi] ⊆ x.lane d)
    (left : view.leftEnd = some (lo.eval t)) (old : view.old = p.eval t)
    (right : view.rightEnd = some (hi.eval t)) :
    (owners x t lo p hi view).Correct (x.family t d) := by
  unfold SpliceView.AnchorOwners.Correct
  rw [left,old,right]
  exact ⟨owner_correct graph dir (lane (by simp : lo ∈ [lo,p,hi])),
    owner_correct graph dir (lane (by simp : p ∈ [lo,p,hi])),
    owner_correct graph dir (lane (by simp : hi ∈ [lo,p,hi]))⟩

/-- Retirement tests the entire patch, including the two retained guards. -/
theorem expires_iff (dir : Direction t J x d)
    (mp : p ∈ x.lane d) (old : view.old = p.eval t)
    (edit : view.Valid (J.side d).toFinset U)
    (mc : c ∈ x.cuts d) (ev : c.symbolic.evalOption t = some k) :
    ¬ k.effective U ↔ p.shortcut = some c.addr ∧
      ∀ q ∈ view.patch, ¬ k.height q.1 < q.2 := by
  rw [dir.owners _ mp _ mc]
  simp only [ev,Option.some.injEq,exists_eq_left']
  constructor
  · intro expired
    have mk : k ∈ x.family t d := List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨c,mc,ev⟩)
    obtain ⟨q,mq,lt⟩ := (dir.active k mk).1
    have eq : q = view.old := by
      by_contra ne
      have before := (edit.before.vertices q).mpr mq
      apply expired
      refine ⟨q,(edit.after.vertices q).mp ?_,lt⟩
      simp only [SpliceView.oldList,List.mem_append,List.mem_singleton] at before
      simp only [SpliceView.newList,List.mem_append]
      tauto
    rw [eq] at lt
    exact ⟨old ▸ lt,fun w mw above => expired ((edit.effective_patch _ lt).mpr ⟨w,mw,above⟩)⟩
  rintro ⟨above,none⟩ active
  obtain ⟨q,mq,lt⟩ := (edit.effective_patch k (by rw [old];exact above)).mp active
  exact none _ mq lt

def expired (x : Data) (t : Params) (d : Bool) (U : Finset Point) :=
  (x.cuts d).toFinset.filter fun c => ∃ k, c.symbolic.evalOption t = some k ∧ ¬ k.effective U

theorem expired_card (graph : Graph x r h) (dir : Direction t J x d)
    (mp : p ∈ x.lane d) (old : view.old = p.eval t)
    (edit : view.Valid (J.side d).toFinset U) : (expired x t d U).card ≤ 1 := by
  have center (q) (m : q ∈ expired x t d U) : q ∈ x.cuts d ∧ p.shortcut = some q.addr := by
    obtain ⟨m,l,eq,off⟩ := Finset.mem_filter.mp m
    have mem := List.mem_toFinset.mp m
    exact ⟨mem,((expires_iff dir mp old edit mem eq).mp off).1⟩
  apply Finset.card_le_one.mpr
  intro a ma b mb
  obtain ⟨m,e⟩ := center a ma
  obtain ⟨n,f⟩ := center b mb
  exact cut_addr_inj graph m n (Option.some.inj (e.symm.trans f))

end CutList

end DCH.Unified.Merger.DisjointCoreWindow
