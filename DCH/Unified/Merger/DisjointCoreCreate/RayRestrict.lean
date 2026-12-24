module
public import DCH.Unified.Merger.DisjointCoreCreate.OriginSweep
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open DCH.JoinDelete.Physical (Directory)
open MergerReplace.Search (atAddr model node)
open MergerBands.Renew (Cursor)
open SymbolicCreate (TaggedPointRow HeapSub)
open TieBookWrapper (Name)
namespace Origins
open MergerInit.Retain

variable {x : Data} {I : Inputs} {d : Directory} {s : Bank} {f h g : Heap} {b : Bool}
  {u : Name}

private theorem path (ads : List ℕ)
    (links : ∀ i (hi : i < ads.length), ∃ r, h.lookup ads[i] = some r ∧
      r 4 = next ads i) : Spine 4 h (front ads) ads := by
  induction ads with
  | nil => rfl
  | cons a as ih =>
    obtain ⟨r,lk,eq⟩ := links 0 (by simp)
    refine ⟨rfl,r,lk,?_⟩
    rw [eq,show next (a::as) 0 = front as by cases as <;> rfl]
    exact ih fun i hi => links (i+1) (by simpa using hi)

theorem restricted (lane_ : Lane x h b)
    (sub : ∀ i ∈ (x.lane b).map Loc.node, g.lookup i = h.lookup i) :
    Cursor g (front ((x.lane b).map Loc.node)) ((x.lane b).map Loc.point) := by
  let xs := x.lane b
  let ns := xs.map Loc.node
  let ps := xs.map Loc.point
  have cell (i : ℕ) (hi : i < xs.length) :
      ∃ r, g.lookup xs[i].node = some r ∧ r 4 = next ns i ∧
        r 0 = .scalar xs[i].point.pt.1 ∧ r 1 = .scalar xs[i].point.pt.2 ∧
        r 2 = .scalar xs[i].point.tag.code := by
    have n : i < ns.length := by simpa [ns] using hi
    have l : i < ps.length := by simpa [ps] using hi
    have ptr : atAddr ns i = xs[i].node := by simp [atAddr,ns,hi]
    have pt : node ps i = xs[i].point := by simp [node,ps,hi]
    have rd := lane_.tagged.nodeRow i l
    rw [show atAddr ((x.lane b).map Loc.node) i = _ from ptr] at rd
    rw [sub _ (List.mem_map_of_mem (List.getElem_mem hi))]
    refine ⟨_,rd,?_,?_,?_,?_⟩
    · change (if i+1 = ps.length then Word.nil else .ptr (atAddr ns (i+1))) = _
      have len : ps.length = ns.length := by simp [ns,ps]
      rw [len,next]
      split
      next e => rw [List.getElem?_eq_none (by omega)];rfl
      next e =>
        have lt : i+1 < ns.length := by omega
        rw [atAddr,List.getElem?_eq_getElem lt];rfl
    · change Word.scalar (node ps i).pt.1 = _;rw [pt]
    · change Word.scalar (node ps i).pt.2 = _;rw [pt]
    change Word.scalar (node ps i).tag.code = _;rw [pt]
  let es := xs.map (fun v => (v.node,v.point))
  refine ⟨es,?_,?_,by simp [es,List.map_map,Function.comp_def,xs]⟩
  · rw [show es.map Prod.fst = ns by simp [es,ns,List.map_map,Function.comp_def]]
    apply path
    intro i hi
    have lt : i < xs.length := by simpa [ns] using hi
    obtain ⟨r,rd,n,_⟩ := cell i lt
    exact ⟨_,by rw [List.getElem_map];exact rd,n⟩
  intro e m
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp m
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hv
  obtain ⟨r,rd,_,pt⟩ := cell i hi
  exact ⟨_,rd,pt⟩


theorem restrictNodes (h : Heap) (ns : List ℕ) :
    ∃ base : Heap, HeapSub base h ∧ (∀ i ∈ ns, base.lookup i = h.lookup i) ∧
      ∀ i ∈ base, i ∈ ns := by
  induction ns with
  | nil => exact ⟨∅,fun i _ l => (Finmap.notMem_empty (Finmap.mem_of_lookup_eq_some l)).elim,
      by simp,fun _ m => (Finmap.notMem_empty m).elim⟩
  | cons i ns ih =>
    obtain ⟨base,sub,eq,only⟩ := ih
    cases e : h.lookup i with
    | none =>
      refine ⟨base,sub,?_,fun j mem => .tail _ (only j mem)⟩
      rintro j (hj : j ∈ i::ns)
      rcases List.mem_cons.mp hj with rfl|m
      · cases k : base.lookup j with
        | none => exact e.symm
        | some v => exact (by rw [sub _ _ k] at e;contradiction)
      exact eq j m
    | some v =>
      refine ⟨base.insert i v,?_,?_,?_⟩
      · intro j r lk
        by_cases ne : j = i
        · subst j;rw [Finmap.lookup_insert] at lk;exact e.trans lk
        rw [Finmap.lookup_insert_of_ne _ ne] at lk
        exact sub _ _ lk
      · intro j m
        by_cases ne : j = i
        · subst j;rw [Finmap.lookup_insert,e]
        rw [Finmap.lookup_insert_of_ne _ ne,eq j ((List.mem_cons.mp m).resolve_left ne)]
      intro j m
      by_cases ne : j = i
      · simp [ne]
      obtain ⟨r,lk⟩ := Finmap.mem_iff.mp m
      rw [Finmap.lookup_insert_of_ne _ ne] at lk
      exact .tail _ (only _ (Finmap.mem_of_lookup_eq_some lk))

end Origins
end DCH.Unified.Merger.DisjointCoreCreate
