module
public import DCH.Unified.Merger.DisjointCoreWindow.MarkDistinct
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

open SymbolicApply

def candidates (x : Data) (lo p hi : Loc) :=
  choices (choiceOf x lo) (choiceOf x p) (choiceOf x hi)

variable {x : Data} {b : Bool} {root : ℕ} {h : Heap} {lo p hi : Loc} {c : Cut}
  {i : ℕ} {s : SymShortcut} {a : Anchors} {τ : Params} {A : Inputs} {view : SpliceView}
  {U : Finset Point}

theorem candidate_origin (graph : Graph x root h) (lane : [lo,p,hi] ⊆ x.lane b)
    (hit : (i,s) ∈ candidates x lo p hi) :
    ∃ c ∈ x.cuts b, (i,s) = (c.addr,lineOf c) := by
  rcases original hit with l|m|r
  · exact choice_mem graph (lane (by simp)) l
  · exact choice_mem graph (lane (by simp)) m
  exact choice_mem graph (lane (by simp)) r

theorem candidate_cover (graph : Graph x root h) (lane : [lo,p,hi] ⊆ x.lane b)
    (mc : c ∈ x.cuts b) (hit : ∃ v ∈ [lo,p,hi], linkedCut x v = some c) :
    (c.addr,lineOf c) ∈ candidates x lo p hi := by
  obtain ⟨v,mv,link⟩ := hit
  have val : word (choiceOf x v) = .ptr c.addr := by simp [choiceOf,word,link,optPtr]
  have m : c.addr ∈ (candidates x lo p hi).map Prod.fst := by
    apply (covers_address ..).mpr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mv
    rcases mv with rfl|rfl|rfl <;> tauto
  obtain ⟨⟨i,k⟩,mk,addr⟩ := List.mem_map.mp m
  obtain ⟨d,md,e⟩ := candidate_origin graph lane mk
  have eq := cut_addr_inj graph mc md (addr.symm.trans (congrArg Prod.fst e))
  rw [eq,← e];exact mk

theorem TestCase.sufficient (tst : TestCase x b a lo hi τ A U view)
    (graph : Graph x root h) (shrink : upperClosure U ⊆ upperClosure (A.side b).toFinset)
    {q : Point} (mq : q ∈ view.patch) (mc : c ∈ x.cuts b) {k : Shortcut}
    (ev : c.symbolic.evalOption τ = some k) (lt : k.height q.1 < q.2) :
    (c.addr,lineOf c) ∈ candidates x lo a.pivot hi := by
  have dir := tst.direction
  have own := owners_correct graph dir tst.lane tst.left tst.old tst.right
  have mk : k ∈ x.family τ b := List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨c,mc,ev⟩)
  have mem := (owners x τ lo a.pivot hi view).sufficient own tst.valid shrink q mq k ⟨mk,lt⟩
  apply candidate_cover graph tst.lane mc
  have link {v : Loc} (m : v ∈ [lo,a.pivot,hi]) (e : ownerAt x τ v = some k) :
      linkedCut x v = some c := by
    obtain ⟨d,eq,eval⟩ := Option.bind_eq_some_iff.mp e
    have md : d ∈ x.cuts b := by
      rw [← lane_side graph (tst.lane m)];exact List.mem_of_find?_eq_some eq
    rw [cut_eval_inj graph dir mc md ev eval];exact eq
  simp only [SpliceView.AnchorOwners.candidates,owners,List.mem_append,Option.mem_toList] at mem
  rcases mem with (l|m)|r
  · exact ⟨lo,by simp,link (by simp) l⟩
  · exact ⟨a.pivot,by simp,link (by simp) m⟩
  exact ⟨hi,by simp,link (by simp) r⟩

end CutList
end DCH.Unified.Merger.DisjointCoreWindow
