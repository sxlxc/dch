module
public import DCH.Unified.Merger.DisjointCoreWindow.ProbeCandidate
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

open DCH.JoinDelete.Physical (Directory)
open Scrubbing

variable {D : Directory} {r cost : ℕ} {I J : Inputs} {K G : Finset Point} {u u' : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {h f : Heap} {s v t : Store R_win 10}
  {pkt : Word} {x : Data} {a : Anchors} {lo hi : Loc} {zs : List SiteData}
open SymbolicApply Filter
open CertRefine.PerturbBridge (wrap)

theorem active_real {U : Finset Point} (K : Finset Point) (b : Bool) (m : p ∈ U) :
    real K b p ∈ activePool U := by
  cases b
  · by_cases flag : p ∈ K
    · simpa [real,flag] using mem_activePool_demoted m
    simpa [real,flag] using mem_activePool_left m
  exact mem_activePool_right m

theorem active_source {U : Finset Point} (sub : I.points ⊆ U) {w : TaggedPoint}
    (m : w ∈ source I K b) : w ∈ activePool U := by
  cases b <;> simp [source,wrap] at m
  all_goals
    rcases m with rfl | rfl | ⟨i,j,m,rfl⟩ | rfl | rfl
    all_goals first
      | exact mem_activePool_boundary U _
      | exact active_real _ _ (sub (Tie.side_in (d:=false) m))
      | exact active_real _ _ (sub (Tie.side_in (d:=true) m))

def cutPts (x : Data) (b : Bool) : Finset Point :=
  ((x.cuts b).flatMap fun c => [c.left.point.pt, c.right.point.pt]).toFinset

theorem active_cut {U : Finset Point} {B : Inputs} {τ : Params} {c : Cut}
    (dir : Direction τ B x b) (mc : c ∈ x.cuts b) (sub : cutPts x b ⊆ U) :
    c.left.point ∈ activePool U ∧ c.right.point ∈ activePool U := by
  obtain ⟨l,r⟩ := dir.cutPool c mc
  have mem {q : Point} (m : q ∈ [c.left.point.pt, c.right.point.pt]) : q ∈ U :=
    sub (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨c,mc,m⟩))
  exact ⟨mem_activePool_of_wellFormed l (mem (by simp)),
    mem_activePool_of_wellFormed r (mem (by simp))⟩

theorem active_packet {U : Finset Point} {w : TaggedPoint} (sub : xs.toFinset ⊆ U)
    (m : w ∈ packet flip b xs) : w ∈ activePool U := by
  obtain ⟨q,mq,rfl⟩ := List.mem_map.mp m
  have mem : q ∈ U := sub (List.mem_toFinset.mpr mq)
  cases flip
  · exact active_real ∅ b mem
  exact mem_activePool_demoted mem

theorem candidate_sign {choice : Choice}
    (graph : Graph x r h) (_logic : Logical x I K u) (choice_ : Candidate x b a choice)
    (flip : Bool) (xs : List Point) :
    ∀ᶠ τ in levels, ∀ B U view, TestCase x b a lo hi τ B U view →
      view.fresh = (packet flip b xs).map (TaggedPoint.eval τ) →
      (detected choice (packet flip b xs) = true ↔ FreshHit x b a τ view) := by
  filter_upwards [suite_agrees (I.points ∪ xs.toFinset ∪ cutPts x b)] with τ suite
  intro B U view tst fresh
  cases choice_ with
  | empty eq => simp [detected,FreshHit,eq,supportedBy]
  | linked c mc owner =>
    have mp := tst.lane (by simp : a.pivot ∈ [lo,a.pivot,hi])
    obtain ⟨k,ev,_⟩ := (tst.direction.owners _ mp _ mc).mp owner
    have match_ : (lineOf c).MatchesAt τ k := by
      unfold SymbolicCreate.SymShortcut.evalOption at ev
      split at ev
      · cases Option.some.inj ev;exact ⟨rfl,rfl⟩
      contradiction
    obtain ⟨ml,mr⟩ := active_cut tst.direction mc (Finset.subset_union_right (s₁ := I.points ∪ xs.toFinset))
    have test (w) (m : w ∈ packet flip b xs) :
        supportedBy (some (c.addr,lineOf c)) w ↔ k.height (w.eval τ).1 < (w.eval τ).2 := by
      have sign := suite.2.2.2.1 _ ml _ mr _
        (active_packet (Finset.subset_union_right.trans Finset.subset_union_left) m)
      simp [supportedBy,strictlyAbove_eq_decide_at match_ sign]
    rw [detected,decide_eq_true_eq]
    constructor
    · rintro ⟨w,m,yes⟩
      exact ⟨c,mc,owner,k,ev,_,fresh.symm ▸ List.mem_map_of_mem m,(test w m).mp yes⟩
    rintro ⟨d,md,e,l,el,w,m,hit⟩
    obtain rfl := cut_addr_inj graph mc md (Option.some.inj (owner.symm.trans e))
    obtain rfl := Option.some.inj (ev.symm.trans el)
    rw [fresh] at m
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
    exact ⟨z,mz,(test z mz).mpr hit⟩

end CutList

end DCH.Unified.Merger.DisjointCoreWindow
