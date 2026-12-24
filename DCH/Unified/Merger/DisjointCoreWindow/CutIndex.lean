module
public import DCH.Unified.Merger.DisjointCoreWindow.Oriented
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

variable {x : Data} {r : ℕ} {h : Heap} {d : Bool} {J : Inputs} {t : Params}
  {c q : Cut} {k : Shortcut} {v : Loc} {view : SpliceView}

theorem cut_eval (dir : Direction t J x d) (mc : c ∈ x.cuts d) :
    ∃ k, c.symbolic.evalOption t = some k ∧ k ∈ x.family t d := by
  have pos := dir.valid c mc
  let k : Shortcut := ⟨_,_,pos⟩
  have eq : c.symbolic.evalOption t = some k := by
    rw [SymbolicCreate.SymShortcut.evalOption,dite_eq_left (show (c.symbolic.left.eval t).1 <
      (c.symbolic.right.eval t).1 from pos)]
    rfl
  exact ⟨_,eq,List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨c,mc,eq⟩)⟩

theorem cut_eval_inj (graph : Graph x r h) (dir : Direction t J x d)
    (mc : c ∈ x.cuts d) (mq : q ∈ x.cuts d)
    (ec : c.symbolic.evalOption t = some k) (eq : q.symbolic.evalOption t = some k) : c = q := by
  have mk : k ∈ x.family t d := List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨c,mc,ec⟩)
  obtain ⟨p,mp,lt⟩ := (dir.active k mk).1
  have mem : p ∈ (x.lane d).map (Loc.eval t) := by
    rw [dir.source]
    exact List.mem_toFinset.mp (upperVertices_subset _ mp)
  obtain ⟨v,mv,rfl⟩ := List.mem_map.mp mem
  exact cut_addr_inj graph mc mq (Option.some.inj
    (((dir.owners v mv c mc).mpr ⟨k,ec,lt⟩).symm.trans ((dir.owners v mv q mq).mpr ⟨k,eq,lt⟩)))

def cutsNear (x : Data) (t : Params) (J : Inputs) (d : Bool) (view : SpliceView) :=
  (x.cuts d).toFinset.filter fun c =>
    ∃ k ∈ view.cutsAt (J.side d).toFinset (x.family t d), c.symbolic.evalOption t = some k

theorem cutsNear_card (graph : Graph x r h) (dir : Direction t J x d) (view : SpliceView) :
    (cutsNear x t J d view).card ≤ 3 := by
  apply le_trans _ (view.cutsAt_card dir.apart)
  apply Finset.card_le_card_of_injOn (fun c => c.symbolic.evalOption t |>.getD
    ⟨(0,0),(1,0),by norm_num⟩)
  · intro c mc
    obtain ⟨k,mk,eq⟩ := (Finset.mem_filter.mp mc).2
    simp only [eq,Option.getD_some];exact mk
  intro c mc q mq eq
  obtain ⟨mc,k,_,a⟩ := Finset.mem_filter.mp mc
  obtain ⟨mq,l,_,b⟩ := Finset.mem_filter.mp mq
  simp only [a,b,Option.getD_some] at eq
  subst l
  exact cut_eval_inj graph dir (List.mem_toFinset.mp mc) (List.mem_toFinset.mp mq) a b

theorem linked_strict (graph : Graph x r h) (dir : Direction t J x d)
    (mv : v ∈ x.lane d) (mc : c ∈ x.cuts d) (ev : c.symbolic.evalOption t = some k) :
    c ∈ linkedCut x v ↔ k.height (v.eval t).1 < (v.eval t).2 := by
  have side := lane_side graph mv
  rw [linked_iff graph (by rw [side];exact mc),dir.owners v mv c mc]
  simp [ev]

/-- Equality is in the closed geometric extent but has no strict-owner link. -/
theorem endpoint_not_linked (graph : Graph x r h) (dir : Direction t J x d)
    (mv : v ∈ x.lane d) (mc : c ∈ x.cuts d) (ev : c.symbolic.evalOption t = some k)
    (eq : k.height (v.eval t).1 = (v.eval t).2) :
    (v.eval t).1 ∈ k.extent (upperClosure (J.side d).toFinset) ∧ c ∉ linkedCut x v := by
  rw [linked_strict graph dir mv mc ev,eq]
  refine ⟨?_,lt_irrefl _⟩
  change ((v.eval t).1,k.height (v.eval t).1) ∈ upperClosure (J.side d).toFinset
  rw [eq,Prod.mk.eta]
  apply subset_upperClosure
  rw [← dir.source]
  exact List.mem_toFinset.mpr (List.mem_map_of_mem mv)

end DCH.Unified.Merger.DisjointCoreWindow
