module
public import DCH.Unified.Merger.SpineFront.Candidates
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

/-- The bank holds the caller's packet, pivot, neighbors, three shortcut
candidates and six owner slots throughout extraction and queue creation. -/
def spineSlabRoutine : Routine 140 10 :=
  .seq 19 (readCandidates.toRoutine 0) (slabBody.bank 16)

def C_slab := 32 + 1 + slabWork

variable {D : Directory} {root k : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {h f : Heap} {b flip : Bool} {p : Point} {xs : List Point} {s : Machine}

/-- Common prefix for both edit modes. Every row remains live at this point. -/
theorem spineSlab_runs_at {x : Data} (at_ : SpineCore.AtView D root I K u k h x p)
    (edit : PerturbedEdit I K b p xs J G flip)
    (sp : Split s.heap h f) (ptr : s.reg 2 = .ptr (u p)) (top : s.reg 31 = .ptr root)
    (dir : DirStored10 D f (I.points ∪ xs.toFinset)) (pkt : Supplied D f (s.reg 1) flip xs) :
    ∃ t owned ext a lo hi rows l r,
      spineSlabRoutine.Runs s t C_slab s.size ∧
      PostSlab root I J K G u b flip p xs h f (low t) owned ext x a lo hi rows l r ∧
      Candidates (bank t) x lo a.pivot hi (s.reg 1) ∧
      DirStored10 D (ext ∪ f) (I.points ∪ xs.toFinset) ∧
      Supplied D (ext ∪ f) (t.reg 124) flip xs ∧
      C_slab + archiveReserve (remainder x (rows.map Prod.snd)) +
        archiveReserve (rows.map Prod.snd) = x.reserve + C_slab ∧
      s.size ≤ C_core * volume I + f.keys.card := by
  obtain ⟨v,owned,ext,a,lo,hi,rows,l,r,run,post⟩ :=
    slabBody_runs_at (s:=low s) at_ edit sp ptr top
  obtain ⟨base,g,tab,live,ov⟩ := post.input
  obtain ⟨y,pre,eq,cand⟩ := readCandidates_runs live ov post.near post.decoded sp (by rw [post.pivot];exact ptr)
  rw [←eq] at run
  have go := slabBody.bank_runs (bank y) run
  unfold low bank at go
  rw [Store.extend_base] at go
  let t := v.extend (bank y)
  have baseEq : low t = v := Store.base_extend ..
  have saved : bank t = bank y := by
    funext i
    simp [bank,t,Store.extra,Store.extend]
  have output : Candidates (bank t) x lo a.pivot hi (s.reg 1) := by rw [saved];exact cand
  have sub : SymbolicCreate.HeapSub f (ext ∪ f) := fun _ _ rd => TieBookWrapper.rightRead post.disjoint rd
  refine ⟨t,owned,ext,a,lo,hi,rows,l,r,?_,baseEq.symm ▸ post,output,
    InitLane.dir_keep sub dir,?_,?_,?_⟩
  · exact (Routine.seq_runs 19 pre go).mono le_rfl (max_le le_rfl pre.output_size)
  · intro replace
    obtain ⟨ns,packet,stored⟩ := pkt replace
    rw [show t.reg 124 = s.reg 1 from output.packet]
    exact ⟨ns,InitLane.packet_keep sub packet,InitLane.dir_keep sub stored⟩
  · obtain ⟨_,_,div⟩ := post.detached
    rw [Nat.add_assoc,div.reserve,Nat.add_comm]
  rw [Store.size,sp.size]
  exact Nat.add_le_add_right at_.space _

theorem spineSlab_runs (rep : SpineCoreRep D root I K u k h)
    (edit : PerturbedEdit I K b p xs J G flip)
    (sp : Split s.heap h f) (ptr : s.reg 2 = .ptr (u p)) (top : s.reg 31 = .ptr root)
    (dir : DirStored10 D f (I.points ∪ xs.toFinset)) (pkt : Supplied D f (s.reg 1) flip xs) :
    ∃ t owned ext x a lo hi rows l r,
      spineSlabRoutine.Runs s t C_slab s.size ∧
      PostSlab root I J K G u b flip p xs h f (low t) owned ext x a lo hi rows l r ∧
      Candidates (bank t) x lo a.pivot hi (s.reg 1) ∧
      DirStored10 D (ext ∪ f) (I.points ∪ xs.toFinset) ∧
      Supplied D (ext ∪ f) (t.reg 124) flip xs ∧
      C_slab + archiveReserve (remainder x (rows.map Prod.snd)) +
        archiveReserve (rows.map Prod.snd) = x.reserve + C_slab ∧
      s.size ≤ C_core * volume I + f.keys.card := by
  obtain ⟨x,at_⟩ := rep.layout
  obtain ⟨t,owned,ext,rest⟩ := spineSlab_runs_at (s:=s)
    ((show SpineCore.AtGraph D root I K u k h x from at_).view p) edit sp ptr top dir pkt
  exact ⟨t,owned,ext,x,rest⟩

end DCH.Unified.Merger.SpineFront
