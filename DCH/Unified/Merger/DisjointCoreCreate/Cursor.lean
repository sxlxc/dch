module
public import DCH.Unified.Merger.DisjointCoreCreate.CutFacts
public import DCH.Unified.Merger.DisjointCoreCreate.BridgeBank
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
namespace Bands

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

theorem cursor (lane_ : Lane x h b) :
    Cursor h (front ((x.lane b).map Loc.node)) ((x.lane b).map Loc.point) := by
  let xs := x.lane b
  let ns := xs.map Loc.node
  let ps := xs.map Loc.point
  have cell (i : ℕ) (hi : i < xs.length) :
      ∃ r, h.lookup xs[i].node = some r ∧ r 4 = next ns i ∧
        r 0 = .scalar xs[i].point.pt.1 ∧ r 1 = .scalar xs[i].point.pt.2 ∧
        r 2 = .scalar xs[i].point.tag.code := by
    have n : i < ns.length := by simpa [ns] using hi
    have l : i < ps.length := by simpa [ps] using hi
    have ptr : atAddr ns i = xs[i].node := by simp [atAddr,ns,hi]
    have pt : node ps i = xs[i].point := by simp [node,ps,hi]
    have rd := lane_.tagged.nodeRow i l
    rw [show atAddr ((x.lane b).map Loc.node) i = _ from ptr] at rd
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

def InputsAt (I : Inputs) (s : Bank) :=
  ∀ b : Bool, Cursor s.heap ((wide s).reg (if b then 3 else 2)) (MergerInit.source I b)

theorem inputs (m : Merged d I f s x u h) : InputsAt I s := by
  intro b
  have src := cursor ((m.body.lanes b).extend (g:=s.heap) (fun _ _ => m.part.read))
  rw [m.sources] at src
  cases b
  · rw [(initial_sources I).1,← show (wide s).reg 2 = front ((x.lane false).map Loc.node) from m.heads 2] at src
    exact src
  rw [(initial_sources I).2,← show (wide s).reg 3 = front ((x.lane true).map Loc.node) from m.heads 3] at src
  exact src

end Bands

end DCH.Unified.Merger.DisjointCoreCreate
