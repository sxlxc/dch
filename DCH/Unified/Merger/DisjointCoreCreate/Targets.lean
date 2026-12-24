module
public import DCH.Unified.Merger.DisjointCoreCreate.Bare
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

open MergerReplace.Search (atAddr model)
open TaggedBridgeSearch
variable {x : DisjointCore.Data} {b : Bool} {h : Heap} {v : Loc} {a i : ℕ}
  {r : Row} {j : Fin 10} {xs : List ℕ}

def Ref (x : DisjointCore.Data) (w : Word) := ∀ a, w = .ptr a → a ∈ x.bodyIds

theorem opt_eq {p : Option ℕ} (e : optPtr p = .ptr a) : p = some a := by
  cases p <;> simp [optPtr] at e ⊢;exact e

theorem ref_prev (sub : xs ⊆ x.bodyIds) (i : ℕ) : Ref x (prev xs i) :=
  fun _ e => sub (List.mem_of_mem_take (List.mem_of_getLast? (opt_eq e)))

theorem ref_next (sub : xs ⊆ x.bodyIds) (i : ℕ) : Ref x (next xs i) :=
  fun _ e => sub (List.mem_of_getElem? (opt_eq e))

theorem ref_head (sub : xs ⊆ x.bodyIds) : Ref x (front xs) :=
  fun _ e => sub (List.mem_of_head? (opt_eq e))

theorem addresses {out : List Loc} (sub : out ⊆ x.all) : ids out ⊆ x.bodyIds := by
  intro _ m
  obtain ⟨v,h,rfl⟩ := List.mem_map.mp m
  exact (refs (sub h)).1

theorem nodes (x : DisjointCore.Data) (b : Bool) : (x.lane b).map Loc.node ⊆ x.bodyIds :=
  fun _ m => refs_map m fun _ mv => (refs mv).2.2

theorem Bare.heads (z : Bare x) (j : Fin 10) : Ref x (headerRow x j) := by
  have l (b : Bool) := ref_head (addresses (x:=x) (out:=x.lane b) (fun _ m => inAll m))
  have n (b : Bool) := ref_head (nodes x b)
  fin_cases j
  · exact l false
  · exact l true
  · exact n false
  · exact n true
  all_goals first | exact ref_head (addresses z.hull) |
    simp [Ref,DisjointCore.headerRow,z.sites,z.cuts,front,optPtr]

theorem node_target (lane_ : Lane x h b) (m : v ∈ x.lane b)
    (lk : h.lookup v.node = some r) (ptr : r j = .ptr a) : a ∈ x.bodyIds := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
  let vs := x.lane b
  have hi' : i < (vs.map Loc.point).length := by simpa [vs] using hi
  have eq : atAddr (vs.map Loc.node) i = vs[i].node := by simp [atAddr,vs,hi]
  rw [← eq] at lk
  have reach := lane_.tagged.closed_ptrs (allowed:=x.bodyIds.toFinset)
    (fun k hk => .inr ⟨_,List.mem_toFinset.mpr (addresses (x:=x) (out:=vs)
      (fun _ m => inAll (b:=b) m) (node_mem vs hk Loc.addr)),rfl⟩) hi' lk j a ptr
  rcases Finset.mem_union.mp reach with c|c
  · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp c
    exact nodes x b (node_mem vs (Finset.mem_range.mp hu) Loc.node)
  exact List.mem_toFinset.mp c

theorem loc_target (z : Bare x) (lane_ : Lane x h b) (m : v ∈ x.lane b)
    (lk : h.lookup v.addr = some r) (ptr : r j = .ptr a) :
    a ∈ x.bodyIds ∨ j = 0 ∧ v.base = some a := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
  obtain ⟨_,_,_,p,q,links,rd⟩ := lane_.cells i hi
  have hv := inAll m
  have both : Ref x p ∧ Ref x q := by
    dsimp only [Data.hullLinks] at links
    split at links <;> obtain ⟨rfl,rfl⟩ := links
    · exact ⟨ref_prev (addresses z.hull) _,ref_next (addresses z.hull) _⟩
    simp [Ref]
  have sub := addresses (x:=x) (out:=x.lane b) (fun _ m => inAll m)
  obtain rfl := Option.some.inj (lk.symm.trans rd)
  obtain ⟨inc,cut⟩ := z.clean _ hv
  fin_cases j <;> simp [locRow,inc,cut,optPtr,TieBookWrapper.bit] at ptr
  · exact .inr ⟨rfl,opt_eq ptr⟩
  · exact .inl (ref_next sub _ _ ptr)
  · exact .inl (ptr ▸ (refs hv).2.1)
  · exact .inl (ref_prev sub _ _ ptr)
  · exact .inl (ptr ▸ (refs hv).2.2)
  · exact .inl (both.1 _ ptr)
  exact .inl (both.2 _ ptr)

end DCH.Unified.Merger.DisjointCoreCreate
