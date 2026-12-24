module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseProgram
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseSkipPins
import Mathlib.Tactic

/-! Resetting affected pins preserves the range traversal invariant. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.AdjacentRun
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {top : Option ℕ} {s : Mem} {c : Cut}

variable {p q : Option ℕ} {a z : Loc} {x : Data} {pre tail : List Loc}

open DisjointCoreWindow
variable {cs left right : List Cut} {u : Cut} {b : Bool} {row : Row}

open Chord
variable {I : Params → Inputs} {y : Loc} {xs ys past mid rest : List Loc}
  {base : Heap} {gone : List Cut} {n : ℕ}

variable {k : Heap} {t : Mem}

open MarkerGap
variable {S T : Finset Point} {H : Finset Shortcut} {gap : MarkerGap S T H}
  {w : Shortcut} {τ : Params}


theorem wash_state (a : State x root h)
    (links : ∀ b, Links h root b (x.cuts b)) (mask : Compressed x h g)
    (inc : vs ⊆ x.lane d) :
    State x root (rinse h vs) ∧ (∀ b, Links (rinse h vs) root b (x.cuts b)) ∧
    Compressed x (rinse h vs) (rinse g vs) := by
  have stable (b) : Stable h (Fuse.rinse h vs) root b (x.cuts b) := by
    have same : Stable h h root b (x.cuts b) := ⟨links b,fun _ _ _ _ => id⟩
    apply same.transfer
    intro i mi
    apply rinse_keep
    intro hit
    obtain ⟨v,mv,rfl⟩ := List.mem_map.mp hit
    exact (off_addr a (inc mv)).2.1 mi
  have clear (b) {v : Loc} (m : v ∈ x.lane b) : v.addr ∉ vs.map Loc.cache := by
    intro hit
    obtain ⟨u,mu,eq⟩ := List.mem_map.mp hit
    exact (off_addr (b:=d) a (inc mu)).2.2 (List.mem_map.mpr ⟨_,mem_all m,eq.symm⟩)
  refine ⟨⟨a.unique,?_,?_,?_,a.order,?_,a.marks⟩,
    fun b => (stable b).toLinks,rinse_mask mask⟩
  · intro i m
    rw [← Finmap.mem_keys,rinse_keys]
    exact Finmap.mem_keys.mpr (a.live _ m)
  · intro b
    obtain ⟨row,lk,key⟩ := a.heads b
    refine ⟨_,(rinse_keep ?_).trans lk,key⟩
    intro m
    obtain ⟨v,mv,eq⟩ := List.mem_map.mp m
    exact (off_addr (b:=b) a (inc mv)).2.1 (List.mem_cons.mpr (.inl eq))
  · intro b
    refine ⟨(a.lanes b).unique,?_⟩
    intro i hi
    obtain ⟨side,virt,⟨_,lk,fields⟩,_,rd,old,link⟩ := (a.lanes b).cells _ hi
    obtain ⟨_,fr,eq,_⟩ := rinse_read (vs:=vs) rd
    refine ⟨side,virt,⟨_,(rinse_keep (clear b (List.getElem_mem hi))).trans lk,fields⟩,
      _,fr,fun j hj => (eq j ?_).trans (old _ hj),(eq 6 (by decide)).trans link⟩
    omega
  intro b c mc
  obtain ⟨l,r,br,pin⟩ := a.guards b c mc
  exact ⟨l,r,br,(stable b).pins _ mc _ _ pin⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.AdjacentRun
