module
public import DCH.Unified.Merger.DisjointCore.PlaceBoth
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore
open PointerMachine HeapFrame DCH.Unified.JoinDelete DCH.Merger
open TieBookWrapper (Heap Row Split Mem Micro)
open FingerTree24Mut (Step)
open scoped Classical


open Overlay PerturbCmp
def SiteData.endAt (s : SiteData) (high : Bool) := if high then s.hi else s.lo
def OriginAt (s : SiteData) (high : Bool) (v : Loc) :=
  (s.endAt high).kind = .established ∧ (s.endAt high).vertex = v

namespace Origins
variable {S T U : Finset Point} {G : Finset Shortcut} {tab : CandidateTable S}
  {t : Params} {p q : SiteEnd S T G} {ss : List SiteData} {v : Loc} {high : Bool}

def Inside (high : Bool) (l z r : ℝ) :=
  if high then l < z ∧ z ≤ r else l ≤ z ∧ z < r

def Unique (high : Bool) (v : Loc) (ss : List SiteData) :=
  ∀ s ∈ ss, OriginAt s high v → ∀ z ∈ ss, OriginAt z high v → s = z

theorem join {l r : List SiteData} (a : Unique high v l) (b : Unique high v r)
    (off : ∀ s ∈ l, OriginAt s high v → ∀ z ∈ r, ¬OriginAt z high v) :
    Unique high v (l++r) := by
  intro s m h z n k
  rcases List.mem_append.mp m with m|m <;> rcases List.mem_append.mp n with n|n
  · exact a s m h z n k
  · exact (off s m h z n k).elim
  · exact (off z n k s m h).elim
  exact b s m h z n k

theorem origin_x {b : BoundRec} (a : b.matches t high p)
    (kind : b.kind = .established) (e : b.vertex = v) : (v.eval t).1 = p.point.1 := by
  cases p with
  | equality => exact (by have u : b.kind = .equality := a.1;rw [u] at kind;contradiction)
  | selected c => exact congrArg Prod.fst ((congrArg (Loc.eval t) e.symm).trans a.2.1)

theorem firstBand {l r : ℝ} {b : SiteBand S T G} {bs}
    (a : SiteBand.Tiling U l r (b::bs)) :
    b.lo < b.hi ∧ SiteBand.Tiling U b.hi r bs := by
  cases a with
  | cons _ _ width rest => exact ⟨width,rest⟩

theorem block (hs : HeldSites tab p q) (align : aligned t hs ss)
    (tile : SiteBand.Tiling U p.point.1 q.point.1 (cellBands hs)) (high : Bool) (v : Loc) :
    Unique high v ss ∧ ∀ s ∈ ss, OriginAt s high v → Inside high p.point.1 (v.eval t).1 q.point.1 := by
  induction hs generalizing ss with
  | done => change ss = [] at align; simp [Unique,align]
  | @step p q r c tail ih =>
    cases ss with
    | nil => contradiction
    | cons s ss =>
      obtain ⟨lo,hi,_,more⟩ := align
      rw [cellBands] at tile
      have edge : p.point.1 < q.point.1 ∧ SiteBand.Tiling U q.point.1 r.point.1 (cellBands tail) :=
        firstBand tile
      obtain ⟨uniq,span⟩ := ih more edge.2
      have first (k : OriginAt s high v) : Inside high p.point.1 (v.eval t).1 q.point.1 := by
        cases high
        · rw [origin_x lo k.1 k.2];exact ⟨le_rfl,edge.1⟩
        rw [origin_x hi k.1 k.2];exact ⟨edge.1,le_rfl⟩
      have le := edge.2.span
      constructor
      · apply join (l:=[s]) (r:=ss) (by simp [Unique]) uniq
        intro z n k w m h
        obtain rfl := List.mem_singleton.mp n
        have l := first k
        have r := span _ m h
        cases high <;> simp only [Inside,Bool.false_eq_true,ite_false,ite_true] at l r <;> linarith
      intro z n k
      rcases List.mem_cons.mp n with rfl|m
      · have l := first k
        cases high <;> simp [Inside] at l ⊢ <;> constructor <;> linarith
      have l := span z m k
      have lt := edge.1
      cases high <;> simp [Inside] at l ⊢ <;> constructor <;> linarith

end Origins
end DCH.Unified.Merger.DisjointCore
