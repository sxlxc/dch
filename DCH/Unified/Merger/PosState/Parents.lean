module

public import DCH.Unified.Merger.PosState.Fast
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PosState
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine DirectLinks
open FingerTree24Mut (Step)
open scoped Classical

namespace Trees
open FingerTree24Mut (NTree Item interleave_mem_iff)

variable {g raw h : Rows 10} {w : Word} {is : List Item} {q : ℕ}

def Parent (g : Rows 10) (i j : ℕ) := ∃ v, g.lookup i = some v ∧ v 2 = .ptr j

theorem top {n p : ℕ} (t : NTree n) (stored : t.NodesStored g p) : Parent g t.rootAddr p := by
  cases n <;> obtain ⟨v,l,r,_⟩ := stored.1 <;> exact ⟨v,l,r⟩

theorem nodes : ∀ {n p : ℕ} (t : NTree n), t.NodesStored g p →
    ∀ i ∈ t.allNodeAddrs, ∃ j, Parent g i j
  | 0,p,t,stored,i,m => by
    obtain ⟨d,hd,hit⟩ := (t.mem_allNodeAddrs_iff i).mp m
    obtain rfl := Nat.eq_zero_of_le_zero hd
    rw [t.levelAt_self] at hit
    obtain rfl := List.mem_singleton.mp hit
    exact ⟨p,top t stored⟩
  | _+1,p,t,stored,i,m => by
    rcases (t.mem_allNodeAddrs_branch i).mp m with rfl|⟨c,mc,hi⟩
    · exact ⟨p,top t stored⟩
    exact nodes c (stored.2.2 c mc) _ hi

theorem items : ∀ {n p : ℕ} (t : NTree n), t.NodesStored g p →
    ∀ a ∈ t.inOrder, ∃ j, Parent g a.addr j
  | 0,_,_,stored,a,m => by
    obtain ⟨v,l,r,_⟩ := stored.2 a m
    exact ⟨_,v,l,r⟩
  | _+1,_,t,stored,a,m => by
    rcases (interleave_mem_iff (t.children.map NTree.inOrder) t.items (by simp [t.hlen]) a).mp m with
      hit|⟨cs,mc,ma⟩
    · obtain ⟨v,l,r,_⟩ := stored.2.1 a hit
      exact ⟨_,v,l,r⟩
    obtain ⟨c,m,rfl⟩ := List.mem_map.mp mc
    exact items c (stored.2.2 c m) _ ma

theorem parents (tree : Splitter.OpenShape w is q g) (i : ℕ) (m : i ∈ g) :
    ∃ j, Parent g i j ∧ j ∈ g := by
  cases tree with
  | empty => exact (Finmap.notMem_empty m).elim
  | live model =>
    have cl := model.closed_ptrs
    obtain ⟨_,t,_,_,_,_,eq,stored,_⟩ := model
    have hit : i ∈ t.allAddrs := List.mem_toFinset.mp (eq ▸ Finmap.mem_keys.mpr m)
    have one : ∃ j, Parent g i j := by
      rcases List.mem_append.mp hit with l|r
      · obtain ⟨a,k,rfl⟩ := List.mem_map.mp l
        exact items t stored a k
      exact nodes t stored i r
    obtain ⟨j,v,l,b⟩ := one
    exact ⟨j,⟨v,l,b⟩,Finmap.mem_keys.mp (cl _ _ l 2 (by decide) _ b)⟩

end Trees

end DCH.Unified.Merger.PosState
