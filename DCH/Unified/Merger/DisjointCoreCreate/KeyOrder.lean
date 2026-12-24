module
public import DCH.Unified.Merger.DisjointCoreCreate.BuildMarked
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

namespace Payload

def bias : Tag → ℝ
  | .boundary ⟨l,e⟩ =>
    let z : ℝ := match l with
      | .outer | .hidden => 2
      | .inner | .gate => 1
    if e then z else -z
  | _ => 0

def index (r : ℝ) (p : TaggedPoint) := p.pt.1 + r*bias p.tag
def key (r : ℝ) (v : Loc) := index r v.point

def Brackets (r : ℝ) (vs : List Loc) :=
  0 < r ∧ ∀ v ∈ vs, -r < v.point.pt.1 ∧ v.point.pt.1 < r

theorem raw (v : Loc) (r : ℝ) (h : v.virtual = false) : key r v = v.point.pt.1 := by
  unfold Loc.virtual at h
  unfold key index
  cases e : v.point.tag <;> simp [e,bias] at *

private theorem bookends {r : ℝ} {xs : List ℝ} (ord : xs.Pairwise (· < ·)) (pos : 0 < r)
    (a : ∀ x ∈ xs, -r < x ∧ x < r) :
    (-(r*2) :: -r :: ((xs ++ [r]) ++ [r*2])).Pairwise (· < ·) := by
  simp only [List.pairwise_cons,List.pairwise_append,List.mem_append,List.mem_cons,
    List.not_mem_nil,or_false,ord,true_and]
  grind

theorem increasing {x : Data} {I : Inputs} {r : ℝ} {b : Bool} (legal : I.Legal)
    (e : (x.lane b).map Loc.point = source I ∅ b) (bound : Brackets r (x.lane b)) :
    ((x.lane b).map (key r)).Pairwise (· < ·) := by
  have on (p : Point) (m : p ∈ I.side b) : -r < p.1 ∧ p.1 < r := by
    have h : real ∅ b p ∈ source I ∅ b := by
      cases b <;> simp [source,wrap,Inputs.side] at m ⊢ <;> grind
    rw [← e] at h
    obtain ⟨v,n,eq⟩ := List.mem_map.mp h
    have z := bound.2 _ n;rw [eq] at z;exact z
  have ord : ((I.side b).map Prod.fst).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    exact (legal.side_canonical b).symm ▸ upperChain_increasing (I.side b).toFinset
  have o := bookends ord bound.1 (by
    intro z n;obtain ⟨v,h,rfl⟩ := List.mem_map.mp n;exact on v h)
  rw [show key r = index r ∘ Loc.point from rfl,← List.map_map,e]
  cases b <;> simpa [source,wrap,guardPt,index,real,bias,Function.comp_def,Inputs.side] using o

end Payload
end DCH.Unified.Merger.DisjointCoreCreate
