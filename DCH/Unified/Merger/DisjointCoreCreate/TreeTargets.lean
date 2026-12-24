module
public import DCH.Unified.Merger.DisjointCoreCreate.PayloadTree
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

open FingerTree24Mut (Item NTree Tree24Model ItemStored interleave_mem_iff)
namespace Payload

variable {h : Heap} {n i j p k : ℕ} {r : Row} {xs : List Item}

private theorem item (t : NTree n) (a : t.NodesStored h p) (it : Item) (m : it ∈ t.inOrder)
    (lk : h.lookup it.addr = some r) : r 9 = it.payload := by
  have pay {q} (b : ItemStored h q it) : r 9 = it.payload := by
    obtain ⟨_,rd,_,_,_,_,_,_,_,e⟩ := b
    rw [Option.some.inj (lk.symm.trans rd)];exact e
  induction n generalizing p with
  | zero => exact pay (a.2 _ m)
  | succ n ih =>
    rcases (interleave_mem_iff (t.children.map NTree.inOrder) t.items (by simp [t.hlen]) it).mp m
      with atRoot|⟨ys,sub,mem⟩
    · exact pay (a.2.1 _ atRoot)
    obtain ⟨c,mc,rfl⟩ := List.mem_map.mp sub
    exact ih c (a.2.2 c mc) mem

private theorem node (t : NTree n) (a : t.NodesStored h p) (m : i ∈ t.allNodeAddrs)
    (lk : h.lookup i = some r) (ptr : r 9 = .ptr j) : j ∈ t.allItemAddrs := by
  have slot (is : List Item) (e : r 9 = optPtr (is[2]?.map Item.addr)) :
      ∃ v ∈ is, v.addr = j := by
    obtain ⟨v,m,q⟩ := Option.map_eq_some_iff.mp (opt_eq (e.symm.trans ptr))
    exact ⟨v,List.mem_of_getElem? m,q⟩
  induction n generalizing p with
  | zero =>
    have e : i = t.addr := by simpa [NTree.allNodeAddrs,NTree.nodeLevels,NTree.levelAt] using m
    subst i
    obtain ⟨⟨_,rd,_,_,_,_,_,_,_,f⟩,_⟩ := a
    exact List.mem_map.mpr (slot t.items (by rw [Option.some.inj (lk.symm.trans rd)];exact f))
  | succ n ih =>
    have mem (v : Item) := interleave_mem_iff (t.children.map NTree.inOrder) t.items
      (by simp [t.hlen]) v
    rcases (t.mem_allNodeAddrs_branch _).mp m with e|⟨c,mc,nc⟩
    · subst i
      obtain ⟨⟨_,rd,_,_,_,_,_,_,_,f⟩,_⟩ := a
      obtain ⟨v,mv,q⟩ := slot t.items (by rw [Option.some.inj (lk.symm.trans rd)];exact f)
      exact List.mem_map.mpr ⟨v,(mem v).mpr (.inl mv),q⟩
    obtain ⟨v,mv,q⟩ := List.mem_map.mp (ih c (a.2.2 c mc) nc)
    exact List.mem_map.mpr ⟨v,(mem v).mpr (.inr ⟨_,List.mem_map_of_mem mc,mv⟩),q⟩

def Targets (h : Heap) (es : List (ℝ × Word)) :=
  ∀ i r, h.lookup i = some r → ∀ f j, r f = .ptr j →
    j ∈ h.keys ∨ ∃ x, (x,Word.ptr j) ∈ es

theorem targets (a : Tree24Model k xs p h) : Targets h (Splitter.values xs) := by
  intro i r lk f j ptr
  by_cases e : f = 9
  · subst f
    obtain ⟨_,t,_,rfl,_,_,keys,stored,_⟩ := a
    have m := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk)
    rw [keys,List.mem_toFinset] at m ⊢
    rcases List.mem_append.mp m with u|u
    · obtain ⟨v,n,rfl⟩ := List.mem_map.mp u
      rw [item t stored v n lk] at ptr
      exact .inr ⟨v.key,List.mem_map.mpr ⟨v,n,congrArg (v.key,·) ptr⟩⟩
    exact .inl (List.mem_append_left _ (node t stored u lk ptr))
  exact .inl (a.closed_ptrs _ _ lk _ e _ ptr)

end Payload
end DCH.Unified.Merger.DisjointCoreCreate
