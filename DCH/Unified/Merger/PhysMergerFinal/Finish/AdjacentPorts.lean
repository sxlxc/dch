module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ActionPorts
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Boundary
open Overlay Historical Exchange Set
open DCH.Merger.Physical.PaperReplace.EqualityIndex
variable {S V T : Finset Point} {H L : Finset Shortcut} {τ : Params}
  {ss us : List SiteData} {view : SpliceView} {l r : Point} {own : SpliceView.AnchorOwners view}
  {z : SiteData} {c : Columns} {tab : CandidateTable V}
  {w : History.Guarded τ S V T H L ss us view l r own}


local notation "prev" => storedRows (UpperChain V) rfl
local notation "Y" => EdgeEquality V S L
local notation "C" => PointCertificate V S L

variable {x : Data} {pre post seg : List SiteData} {a b : ℝ} {y : SiteData}

theorem prev_eq (ord : Ordered x c) (cut : spine x = pre ++ y :: post) (m : z ∈ spine x)
    (eq : c.hi z = c.lo y) : pre.getLast? = some z := by
  have pair := ord.sorted
  have wy := ord.width _ (show y ∈ spine x by simp [cut])
  rw [cut] at m pair
  obtain ⟨f,g,_⟩ := List.pairwise_append.mp pair
  rcases List.mem_append.mp m with left|right
  · have ne : pre ≠ [] := by rintro rfl;cases left
    obtain ⟨u,v,rfl⟩ : ∃ u v, pre = u ++ [v] :=
      ⟨_,_,(List.dropLast_append_getLast ne).symm⟩
    rcases List.mem_append.mp left with mu|mv
    · have edge := ord.adjacent u v y post (by simpa using cut)
      have wv := ord.width _ (show v ∈ spine x by simp [cut])
      have le := (List.pairwise_append.mp f).2.2 z mu v List.mem_cons_self
      exact (wv.not_ge (edge.le.trans (eq.ge.trans le))).elim
    obtain rfl := List.mem_singleton.mp mv
    simp
  rcases List.mem_cons.mp right with rfl|t
  · exact (wy.ne' eq).elim
  have wz := ord.width _ (show z ∈ spine x by simp [cut,t])
  exact (wy.not_ge (((List.pairwise_cons.mp g).1 z t).trans (wz.le.trans_eq eq))).elim

theorem first_site (cut : spine x = pre ++ (seg ++ post)) (tile : Interval c a b seg)
    (lt : a < b) : ∃ v tail, spine x = pre ++ v :: tail ∧ c.lo v = a := by
  cases tile with
  | done => exact (lt_irrefl _ lt).elim
  | step eq _ => exact ⟨_,_,cut,eq⟩

theorem last_site (cut : spine x = pre ++ (seg ++ post)) (tile : Interval c a b seg)
    (ne : seg ≠ []) : ∃ v head, spine x = head ++ v :: post ∧ c.hi v = b := by
  induction tile generalizing pre with
  | done => contradiction
  | @step a b z zs _ tail ih =>
    by_cases e : zs = []
    · subst zs
      cases tail
      exact ⟨z,pre,cut,rfl⟩
    exact ih (pre:=pre++[z]) (by simpa using cut) e

theorem boundary_edges (ord : Ordered x c) (cut : spine x = pre ++ (seg ++ post))
    (tile : Interval c a b seg) (lt : a < b) (m : z ∈ spine x) :
    (pre.getLast? = some z ↔ c.hi z = a) ∧ (post.head? = some z ↔ c.lo z = b) := by
  obtain ⟨v,tail,l,lo⟩ := first_site cut tile lt
  have ne : seg ≠ [] := by rintro rfl;cases tile;exact lt_irrefl _ lt
  obtain ⟨u,head,r,hi⟩ := last_site cut tile ne
  refine ⟨⟨?_,fun e => prev_eq ord l m (e.trans lo.symm)⟩,⟨?_,?_⟩⟩
  · intro eq
    have h : pre ≠ [] := by rintro rfl;contradiction
    rw [List.getLast?_eq_some_getLast h,Option.some.injEq] at eq
    have split : pre = pre.dropLast ++ [z] := by
      rw [←eq,List.dropLast_append_getLast]
    exact (ord.adjacent pre.dropLast z v tail (by rw [split] at l;simpa using l)).trans lo
  · cases post with
    | nil => simp
    | cons y ys =>
      simp only [List.head?_cons,Option.some.injEq]
      rintro rfl
      exact (ord.adjacent _ _ _ _ r).symm.trans hi
  intro eq
  obtain ⟨more,rfl⟩ := ord.follows r m (eq.trans hi.symm)
  rfl

end Boundary

end DCH.Unified.Merger.PhysMergerFinal.Finish
