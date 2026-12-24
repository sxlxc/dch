module

public import DCH.Unified.Merger.PhysMergerWindow.Tape
public import DCH.Unified.Merger.PhysMergerImpl.Post
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerWindow
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands
open FingerTree24Mut (Step)
open scoped Classical

namespace Tape
open SymbolicCreate PointerBridgeSearch
open SymbolicBridgeSearch (SymSearchChain)

structure Slice (base : Rows 10) (p stop : Word) (vs : List TaggedPoint) : Prop where
  points : ∃ xs : List Patch.Entry, Path base stop p xs ∧
    (∀ x ∈ xs, SymbolicCreate.TaggedPointRow base x.1 x.2) ∧ xs.map Prod.snd = vs

def atNode (a : ℕ → ℕ) (A : SymSearchChain) (i : ℕ) :=
  if i < A.length then Word.ptr (a i) else .nil

def points (A : SymSearchChain) (lo n : ℕ) :=
  (List.range' lo n).map (fun i => (A.node i).point)

theorem slice {h : Rows 10} {a : ℕ → ℕ} {A : SymSearchChain} {j : Links}
    (chain : PtrChainStored h a A j) {lo n : ℕ} (bound : lo+n ≤ A.length) :
    Slice h (atNode a A lo) (atNode a A (lo+n)) (points A lo n) := by
  induction n generalizing lo with
  | zero => exact ⟨[],rfl,by simp,rfl⟩
  | succ n ih =>
    have hi : lo < A.length := by omega
    obtain ⟨⟨xs,path,pts,eq⟩⟩ := ih (lo:=lo+1) (by omega)
    have len : lo+n.succ = lo+1+n := by omega
    have diff : Word.ptr (a lo) ≠ atNode a A (lo+1+n) := by
      unfold atNode
      split
      · rename_i hj
        intro e
        have := chain.injective _ hi _ hj (Word.ptr.inj e)
        omega
      simp
    have next : ptrRow a A j lo 4 = atNode a A (lo+1) := by
      change (if lo+1 = A.length then Word.nil else .ptr (a (lo+1))) = _
      unfold atNode
      split_ifs <;> first | rfl | omega
    rw [len]
    refine ⟨(a lo,(A.node lo).point)::xs,⟨by simp [atNode,hi],diff,_,
      chain.nodeRow _ hi,by rw [next];exact path⟩,?_,?_⟩
    · intro x m
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨_,chain.nodeRow _ hi,rfl,rfl,rfl⟩
      exact pts _ m
    simp [points,List.range'_succ,eq]

theorem Slice.project {base : Rows 10} {s : Mem} {vs : List TaggedPoint}
    (a : Slice base (s.reg 0) (s.reg 10) vs) (inc : HeapSub base s.heap) :
    ∃ t g ads, Tape.project.Runs s t (26*vs.length+11) (s.size+vs.length) ∧
      t.heap = g ∪ s.heap ∧ g.Disjoint s.heap ∧ g.keys = ads.toFinset ∧ ads.Nodup ∧
      ads.length = vs.length ∧ Spine 2 g (t.reg 0) ads ∧
      t.reg 0 = Arena.front ads .nil ∧ PtCells base g vs ads := by
  obtain ⟨xs,path,pts,rfl⟩ := a.points
  rw [List.length_map]
  exact project_runs (path.mono inc) pts

end Tape

end DCH.Unified.Merger.PhysMergerWindow
