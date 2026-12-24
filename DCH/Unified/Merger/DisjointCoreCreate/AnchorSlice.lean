module
public import DCH.Unified.Merger.DisjointCoreCreate.AnchorSplit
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

open MergerInit SymbolicCreate Archive Bridge DCH.MarkerGap
namespace Anchors

variable {t : Params} {I J : Inputs} {x : Data} {d : Bool}

theorem taken (test : Marker → Bool) (ms : List Marker) :
    ∀ m ∈ (readWhile test ms).taken, test m = true := by
  induction ms with
  | nil => simp [readWhile]
  | cons m ms ih =>
    cases e : test m <;> simp [readWhile,e]
    exact ih

theorem sliced (pr : Projection x I J t) (cmp : Accurate I.points t)
    (gs : List SymGap) (ms : List Marker)
    (bounds : ∀ g ∈ gs, Cross (x.lane d) (x.lane (!d)) g.lo ∧ Cross (x.lane d) (x.lane (!d)) g.hi)
    (orig : ∀ m ∈ ms, Source (x.lane d) m.origin ∧ Eligible I.points t m.origin)
    (safe : ∀ g ∈ gs, SafeGap I.points t g)
    (order : gs.Pairwise (ordered t)) (w : ∀ g ∈ gs, lt t g)
    (sort : ms.Pairwise (fun p q => p.origin.evalX t < q.origin.evalX t)) :
    Placed (x.lane d) (x.lane (!d)) t (slice gs ms) ∧
      ∀ g ∈ slice gs ms, ∃ h ∈ gs, h.lo.evalX t ≤ g.lo.evalX t := by
  induction gs generalizing ms with
  | nil => exact ⟨⟨by simp [slice],.nil,by simp [slice]⟩,by simp [slice]⟩
  | cons g gs ih =>
    let p := takeBand g ms
    have all : p.taken++p.rest = ms := Overlay.readWhile_append ..
    obtain ⟨ord,rem,_⟩ := List.pairwise_append.mp (all ▸ sort)
    obtain ⟨a,b⟩ := bounds _ List.mem_cons_self
    obtain ⟨l,r⟩ := safe _ List.mem_cons_self
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp order
    obtain ⟨rest,covers⟩ := ih p.rest (fun _ m => bounds _ (.tail _ m))
      (fun _ m => orig _ (all ▸ List.mem_append_right _ m))
      (fun _ m => safe _ (.tail _ m)) tail (fun _ m => w _ (.tail _ m)) rem
    have inside_ (m) (mem : m ∈ keepBand g p.taken) :
        Interior (x.lane d) m.origin ∧ g.lo.evalX t < m.origin.evalX t ∧
        m.origin.evalX t < g.hi.evalX t := by
      obtain ⟨mem,lo⟩ := List.mem_filter.mp mem
      have hi : symLtX m.origin g.hi := taken _ _ _ mem
      obtain ⟨src,ok⟩ := orig m (all ▸ List.mem_append_left _ mem)
      rw [cmp _ _ l ok,decide_eq_true_eq] at lo
      rw [cmp _ _ ok r,decide_eq_true_eq] at hi
      exact ⟨surrounded pr a b src lo hi,lo,hi⟩
    obtain ⟨part,limits⟩ := partition _ (.inl a) (.inl b) (w _ List.mem_cons_self) inside_ (ord.filter _)
    rw [slice]
    refine ⟨part.append rest ?_,?_⟩
    · intro u m v n
      obtain ⟨h,i,le⟩ := covers v n
      exact (limits u m).2.trans ((head h i).trans le)
    intro u m
    rcases List.mem_append.mp m with m|n
    · exact ⟨g,List.mem_cons_self,(limits u m).1⟩
    obtain ⟨h,i,le⟩ := covers u n
    exact ⟨h,.tail _ i,le⟩

end Anchors
end DCH.Unified.Merger.DisjointCoreCreate
